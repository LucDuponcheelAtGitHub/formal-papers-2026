module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SchwarzFunction
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2608_12844.Selector
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import PaperLib.Analysis.Complex.SymmetricJordanMap
import PaperLib.MeasureTheory.Geometric.CurveArcLength
import Papers.arxiv_2608_12844.AnalyticBoundaryExtension
import Papers.arxiv_2608_12844.ComponentSeparation
import Papers.arxiv_2608_12844.JordanSeparation
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-!
# The Analytic Jordan Case of the Hayman--Wu Theorem

This module formalizes Section 3 ("The analytic Jordan case") of Paata Ivanisvili's paper
*"The Hayman--Wu constant is $\pi^2$"* (`arXiv:2608.12844`), proving the sharp upper bound
`μH[1] (f '' (Ω ∩ ℝ)) ≤ π²` for any conformal map `f : Ω → 𝔻` on a bounded analytic Jordan
domain `Ω ⊆ ℂ` under standard Lean axioms.

Given `Ω`, `Ω* = conj '' Ω`, and `U = Ω ∩ Ω*`:

1. **Symmetric maps on real-slice components**: every real-slice component `L_k` of `Ω ∩ ℝ`
   corresponds to a conjugation-symmetric Jordan component `V_k` of `U` admitting a symmetric
   Carathéodory map `G_k : ℍ → V_k` sending `i ℝ₊` onto `L_k` (`component_exists_symmetric_map`).
2. **Contact selector construction**: cutting `(0, ∞)` at the preimages under `G_k` of
   `∂Ω ∩ ∂Ω*` (when `Ω ≠ Ω*`) and choosing, from each reflected interval pair, the one mapped into
   `∂Ω` yields a finite pairwise-disjoint family of open intervals whose union `E_k` is a contact
   selector mapped into `∂V_k ∩ ∂Ω` (`exists_contactSelector_partition_of_symmetric_map`).
3. **Component-level selector estimate (`\eqref{eq:component-estimate}`)**: Schwarz reflection of
   `G_k` across each selected interval (applied to `D := Ω`) and global Schwarz reflection `f_ext`
   of `f` across `∂Ω` yield `μH[1] (f '' L_k) ≤ (π / 2) * μH[1] (f_ext '' A_k)` where
   `A_k = G_k(E_k)` (`component_selector_estimate_of_symmetric_map`,
   `component_contact_selector_estimate`).
4. **Boundary sum and analytic Jordan bound (`\eqref{eq:analytic-Jordan}`)**: by boundary
   separation of distinct components (`\eqref{eq:classical-separation}`), injectivity of `f_ext`
   on `closure Ω`, and `μH[1] (sphere 0 1) = 2π`, the boundary measures sum to at most `2π`
   (`boundary_sum_hausdorffMeasure_le_two_pi`), yielding `μH[1] (f '' (Ω ∩ ℝ)) ≤ π²`
   (`analyticJordan_haymanWu_upper_bound`).

## Main declarations

* `Papers.«arxiv-2608.12844».component_exists_symmetric_map`
* `Papers.«arxiv-2608.12844».exists_contactSelector_partition_of_symmetric_map`
* `Papers.«arxiv-2608.12844».component_selector_estimate_of_symmetric_map`
* `Papers.«arxiv-2608.12844».component_contact_selector_estimate`
* `Papers.«arxiv-2608.12844».boundary_sum_hausdorffMeasure_le_two_pi`
* `Papers.«arxiv-2608.12844».analyticJordan_haymanWu_upper_bound`

## Source correspondence

Corresponds to Section 3 of `S-V3.tex`:
* `\eqref{eq:Gk}` and `\eqref{eq:Gk-symmetry}`: `component_exists_symmetric_map`.
* Construction of `E_k` and `A_k`: `exists_contactSelector_partition_of_symmetric_map`.
* `\eqref{eq:component-estimate}`: `component_selector_estimate_of_symmetric_map`,
  `component_contact_selector_estimate`.
* `\sum_k ℋ¹(f(A_k)) ≤ 2π`: `boundary_sum_hausdorffMeasure_le_two_pi`.
* `\eqref{eq:analytic-Jordan}`: `analyticJordan_haymanWu_upper_bound`.

-/

public section

namespace Papers.arxiv_2608_12844

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Function Real

/-! ### Contact-Selector Partition Construction -/

/-- Negation preserves `IsOpenInterval`. -/
private lemma isOpenInterval_neg_image {J : Set ℝ} (hJ : IsOpenInterval J) :
    IsOpenInterval (Neg.neg '' J) := by
  rw [isOpenInterval_iff] at hJ ⊢
  exact ⟨hJ.1.image _, (Homeomorph.neg ℝ).isOpen_image.mpr hJ.2.1,
    hJ.2.2.image _ continuous_neg.continuousOn⟩

/-- Any open subset of `ℝ` has measurable image in `ℂ` under a continuous map on it. -/
private lemma measurableSet_image_of_continuousOn_of_isOpen {f : ℝ → ℂ} {E : Set ℝ}
    (hEo : IsOpen E) (hf : ContinuousOn f E) :
    MeasurableSet (f '' E) := by
  rcases E.eq_empty_or_nonempty with rfl | _
  · simp
  have hK : ∀ t ∈ E, ∃ p q : ℚ, t ∈ Set.Ioo (p : ℝ) q ∧ Set.Icc (p : ℝ) q ⊆ E := fun t ht => by
    obtain ⟨u, v, huv, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hEo.mem_nhds ht)
    obtain ⟨p, hup, hpt⟩ := exists_rat_btwn huv.1
    obtain ⟨q, htq, hqv⟩ := exists_rat_btwn huv.2
    exact ⟨p, q, ⟨hpt, htq⟩, (Set.Icc_subset_Ioo hup hqv).trans hsub⟩
  let Q := { pq : ℚ × ℚ // Set.Icc (pq.1 : ℝ) pq.2 ⊆ E }
  have hcover : E = ⋃ pq : Q, Set.Icc (pq.1.1 : ℝ) pq.1.2 := by
    refine Subset.antisymm (fun t ht => ?_) (iUnion_subset fun pq => pq.2)
    obtain ⟨p, q, htpq, hsub⟩ := hK t ht
    exact mem_iUnion.mpr ⟨⟨(p, q), hsub⟩, Set.Ioo_subset_Icc_self htpq⟩
  rw [hcover, image_iUnion]
  exact MeasurableSet.iUnion fun pq =>
    (isCompact_Icc.image_of_continuousOn (hf.mono pq.2)).isClosed.measurableSet

/-- Partition `(a, ∞) \ F` for a finite set `F ⊆ (a, ∞)` into finitely many pairwise-disjoint
open intervals. -/
private lemma exists_partition_Ioi_sdiff_finset :
    ∀ (k : ℕ) (a : ℝ) (F : Finset ℝ), F.card = k → (∀ x ∈ F, a < x) →
      ∃ (n : ℕ) (J : Fin n → Set ℝ),
        (∀ i, IsOpenInterval (J i)) ∧
        (Pairwise fun i j => Disjoint (J i) (J j)) ∧
        (∀ i, J i ⊆ Set.Ioi a) ∧
        (⋃ i, J i) = Set.Ioi a \ (F : Set ℝ)
  | 0, a, F, hk, _ => by
    have hF : F = ∅ := Finset.card_eq_zero.mp hk
    refine ⟨1, fun _ => Set.Ioi a, fun _ => isOpenInterval_Ioi a, ?_, fun _ => Subset.rfl, ?_⟩
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    · simp [iUnion_const, hF]
  | m + 1, a, F, hk, hF => by
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    let b : ℝ := F.min' hFne
    have hb_mem : b ∈ F := Finset.min'_mem F hFne
    have hab : a < b := hF b hb_mem
    let F' : Finset ℝ := F.erase b
    have hF'_card : F'.card = m := by
      rw [Finset.card_erase_of_mem hb_mem, hk, Nat.add_sub_cancel]
    have hF'_gt : ∀ x ∈ F', b < x := fun x hx =>
      lt_of_le_of_ne (F.min'_le x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm
    obtain ⟨n', J', hJ'_int, hJ'_disj, hJ'_sub, hJ'_cov⟩ :=
      exists_partition_Ioi_sdiff_finset m b F' hF'_card hF'_gt
    let J : Fin (n' + 1) → Set ℝ := Fin.cases (Set.Ioo a b) J'
    refine ⟨n' + 1, J, ?_, ?_, ?_, ?_⟩
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · exact isOpenInterval_Ioo hab
      · exact hJ'_int i'
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd rfl hij
      · dsimp only [J, Fin.cases_zero, Fin.cases_succ]
        exact Set.disjoint_left.mpr fun x hx1 hx2 => lt_asymm hx1.2 (hJ'_sub j' hx2)
      · dsimp only [J, Fin.cases_zero, Fin.cases_succ]
        exact Set.disjoint_left.mpr fun x hx1 hx2 => lt_asymm hx2.2 (hJ'_sub i' hx1)
      · exact hJ'_disj (fun h => hij (congrArg Fin.succ h))
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · exact fun _ hx => hx.1
      · exact (hJ'_sub i').trans (Set.Ioi_subset_Ioi hab.le)
    · have hunion : (⋃ i, J i) = Set.Ioo a b ∪ ⋃ j', J' j' := by
        ext x
        simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, J, Fin.cases_zero, Fin.cases_succ]
      rw [hunion, hJ'_cov]
      ext x
      simp only [mem_union, mem_Ioo, Set.mem_sdiff, mem_Ioi, Finset.mem_coe, F',
        Finset.mem_erase, not_and]
      constructor
      · rintro (⟨hax, hxb⟩ | ⟨hbx, hnot⟩)
        · refine ⟨hax, fun hxF => ?_⟩
          exact absurd (F.min'_le x hxF) (not_le_of_gt hxb)
        · refine ⟨hab.trans hbx, fun hxF => hnot hbx.ne' hxF⟩
      · rintro ⟨hax, hxF⟩
        have hne : x ≠ b := fun h => hxF (h ▸ hb_mem)
        rcases lt_or_gt_of_ne hne with hxb | hbx
        · exact Or.inl ⟨hax, hxb⟩
        · exact Or.inr ⟨hbx, fun _ hx => hxF hx⟩

/-- Given a symmetric map `G` on a Jordan component `V ⊆ Ω ∩ conj '' Ω` sending `{im = 0}`
injectively into `frontier V ⊆ frontier Ω ∪ frontier (conj '' Ω)`, construct a finite family of
pairwise-disjoint open intervals `J i` whose union is a contact selector mapped by `G` into
`frontier V ∩ frontier Ω`. -/
theorem exists_contactSelector_partition_of_symmetric_map
    {Ω V : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    (hV_fr_sub : frontier V ⊆ frontier Ω ∪ frontier (starRingEnd ℂ '' Ω))
    {G : ℂ → ℂ} (hGc : ContinuousOn G {z : ℂ | 0 ≤ z.im})
    (hG_fr : ∀ x : ℝ, G (x : ℂ) ∈ frontier V)
    (hG_inj : Set.InjOn (fun x : ℝ => G (x : ℂ)) Set.univ)
    (hG_symm : ∀ z : ℂ, 0 ≤ z.im → G (-(starRingEnd ℂ z)) = starRingEnd ℂ (G z)) :
    ∃ (n : ℕ) (J : Fin n → Set ℝ),
      (∀ i, IsOpenInterval (J i)) ∧
      (Pairwise fun i j => Disjoint (J i) (J j)) ∧
      IsContactSelector (⋃ i, J i) ∧
      (∀ i, Set.MapsTo (fun x : ℝ => G (x : ℂ)) (J i) (frontier Ω)) ∧
      G '' (Complex.ofReal '' (⋃ i, J i)) ⊆ frontier V ∩ frontier Ω := by
  classical
  let Ωc : Set ℂ := starRingEnd ℂ '' Ω
  by_cases hsymm : Ω = Ωc
  · have hfr_eq : frontier Ωc = frontier Ω := by simp [Ωc, ← hsymm]
    refine ⟨1, fun _ => Set.Ioi (0 : ℝ), fun _ => isOpenInterval_Ioi 0, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    · simpa [iUnion_const] using isContactSelector_Ioi
    · intro _ x _
      rcases hV_fr_sub (hG_fr x) with hx | hx
      · exact hx
      · exact hfr_eq ▸ hx
    · rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
      refine ⟨hG_fr x, ?_⟩
      rcases hV_fr_sub (hG_fr x) with hx | hx
      · exact hx
      · exact hfr_eq ▸ hx
  · have hS_fin : (frontier Ω ∩ frontier Ωc).Finite :=
      finite_frontier_inter_conj_of_ne hΩ hΩ_an hsymm
    let S : Set ℂ := frontier Ω ∩ frontier Ωc
    let P : Set ℝ := {x : ℝ | 0 < x ∧ G (x : ℂ) ∈ S}
    have hP_fin : P.Finite := by
      have hpre : {x : ℝ | G (x : ℂ) ∈ S}.Finite :=
        hS_fin.preimage fun x _ y _ h => hG_inj (mem_univ x) (mem_univ y) h
      exact hpre.subset fun x hx => hx.2
    let F : Finset ℝ := hP_fin.toFinset
    have hF_coe : (F : Set ℝ) = P := hP_fin.coe_toFinset
    have hF_pos : ∀ x ∈ F, (0 : ℝ) < x := fun x hx => by
      have : x ∈ P := hF_coe ▸ hx
      exact this.1
    obtain ⟨n, Jp, hJp_int, hJp_disj, hJp_sub, hJp_cov⟩ :=
      exists_partition_Ioi_sdiff_finset F.card 0 F rfl hF_pos
    have hJp_covP : (⋃ i, Jp i) = Set.Ioi (0 : ℝ) \ P := hJp_cov.trans (by rw [hF_coe])
    have hG_real_cont : Continuous (fun x : ℝ => G (x : ℂ)) :=
      continuous_iff_continuousAt.mpr fun x => by
        have hcont_at : ContinuousWithinAt G {z : ℂ | 0 ≤ z.im} (x : ℂ) := hGc (x : ℂ) (by simp)
        have hlim : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 x) (𝓝[{z : ℂ | 0 ≤ z.im}] (x : ℂ)) :=
          tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto,
            Eventually.of_forall fun t => by simp⟩
        exact hcont_at.tendsto.comp hlim
    let K : Fin n → Set ℂ := fun i => G '' (Complex.ofReal '' Jp i)
    have hK_dich : ∀ i, K i ⊆ frontier Ω ∨ K i ⊆ frontier Ωc := by
      intro i
      have hKi_pre : IsPreconnected (K i) := by
        rw [show K i = (fun x : ℝ => G (x : ℂ)) '' Jp i by ext z; simp [K]]
        exact ((isOpenInterval_iff _).mp (hJp_int i)).2.2.image _ hG_real_cont.continuousOn
      have hKi_cov : K i ⊆ (frontier Ωc)ᶜ ∪ (frontier Ω)ᶜ := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hxP : x ∈ Set.Ioi (0 : ℝ) \ P := hJp_covP ▸ mem_iUnion.mpr ⟨i, hx⟩
        have hnotS : G (x : ℂ) ∉ S := fun hS => hxP.2 ⟨hxP.1, hS⟩
        rcases hV_fr_sub (hG_fr x) with hΩx | hΩcx
        · exact Or.inl fun h => hnotS ⟨hΩx, h⟩
        · exact Or.inr fun h => hnotS ⟨h, hΩcx⟩
      have hKi_disj : K i ∩ ((frontier Ωc)ᶜ ∩ (frontier Ω)ᶜ) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        rintro _ ⟨⟨_, ⟨x, _, rfl⟩, rfl⟩, hnotc, hnot⟩
        exact (hV_fr_sub (hG_fr x)).elim hnot hnotc
      rcases (isPreconnected_iff_subset_of_disjoint.mp hKi_pre)
          (frontier Ωc)ᶜ (frontier Ω)ᶜ isClosed_frontier.isOpen_compl
          isClosed_frontier.isOpen_compl hKi_cov hKi_disj with hl | hr
      · left
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact (hV_fr_sub (hG_fr x)).resolve_right (hl ⟨(x : ℂ), ⟨x, hx, rfl⟩, rfl⟩)
      · right
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact (hV_fr_sub (hG_fr x)).resolve_left (hr ⟨(x : ℂ), ⟨x, hx, rfl⟩, rfl⟩)
    let J : Fin n → Set ℝ := fun i => if K i ⊆ frontier Ω then Jp i else Neg.neg '' Jp i
    have hJ_int : ∀ i, IsOpenInterval (J i) := fun i => by
      dsimp only [J]
      split_ifs
      · exact hJp_int i
      · exact isOpenInterval_neg_image (hJp_int i)
    have hJ_disj : Pairwise fun i j => Disjoint (J i) (J j) := by
      intro i j hij
      dsimp only [J]
      split_ifs with hi hj hj
      · exact hJp_disj hij
      · exact Set.disjoint_left.mpr fun x hxi ⟨y, hyj, hyx⟩ =>
          lt_asymm (hJp_sub i hxi) (by rw [← hyx]; exact neg_lt_zero.mpr (hJp_sub j hyj))
      · exact Set.disjoint_left.mpr fun x ⟨y, hyi, hyx⟩ hxj =>
          lt_asymm (hJp_sub j hxj) (by rw [← hyx]; exact neg_lt_zero.mpr (hJp_sub i hyi))
      · refine Set.disjoint_left.mpr fun x ⟨y₁, hy₁, hy₁x⟩ ⟨y₂, hy₂, hy₂x⟩ => ?_
        have hy_eq : y₁ = y₂ := neg_injective (hy₁x.trans hy₂x.symm)
        exact (Set.disjoint_left.mp (hJp_disj hij)) hy₁ (hy_eq ▸ hy₂)
    have hfr_c : frontier Ωc = starRingEnd ℂ '' frontier Ω := by
      convert (Complex.conjCLE.toHomeomorph.image_frontier Ω).symm using 2 <;> rfl
    have hJ_fr : ∀ i, Set.MapsTo (fun x : ℝ => G (x : ℂ)) (J i) (frontier Ω) := by
      intro i y hy
      dsimp only [J] at hy
      split_ifs at hy with hKi
      · exact hKi ⟨(y : ℂ), ⟨y, hy, rfl⟩, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := hy
        have hGx_c : G (x : ℂ) ∈ frontier Ωc :=
          (hK_dich i).resolve_left hKi ⟨(x : ℂ), ⟨x, hx, rfl⟩, rfl⟩
        rw [hfr_c] at hGx_c
        obtain ⟨w, hw, hw_eq⟩ := hGx_c
        have hsymm_x : G ((-x : ℝ) : ℂ) = starRingEnd ℂ (G (x : ℂ)) := by
          have h1 : ((-x : ℝ) : ℂ) = -(starRingEnd ℂ (x : ℂ)) := by simp
          rw [h1]
          exact hG_symm (x : ℂ) (by simp)
        change G ((-x : ℝ) : ℂ) ∈ frontier Ω
        rw [hsymm_x, ← hw_eq, starRingEnd_self_apply]
        exact hw
    have hE_sel : IsContactSelector (⋃ i, J i) := by
      let E : Set ℝ := ⋃ i, J i
      rw [isContactSelector_def]
      have hP_null : (volume.restrict (Set.Ioi (0 : ℝ))) P = 0 := by
        rw [Measure.restrict_apply' measurableSet_Ioi]
        exact measure_mono_null Set.inter_subset_left (hP_fin.measure_zero volume)
      have hae_notP : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), x ∉ P :=
        ae_iff.mpr (by simpa using hP_null)
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_notP] with x hx0 hxP
      have hx_cov : x ∈ ⋃ i, Jp i := hJp_covP ▸ ⟨hx0, hxP⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx_cov
      have hmem_Jp_unique : ∀ {j : Fin n}, x ∈ Jp j → j = i := fun {j} hxj => by
        by_contra hne
        exact (Set.disjoint_left.mp (hJp_disj hne)) hxj hxi
      by_cases hKi : K i ⊆ frontier Ω
      · left
        have hxE : x ∈ E := mem_iUnion.mpr ⟨i, by simp only [J, hKi, ↓reduceIte]; exact hxi⟩
        refine ⟨hxE, fun hnegE => ?_⟩
        obtain ⟨j, hnxj⟩ := mem_iUnion.mp hnegE
        by_cases hKj : K j ⊆ frontier Ω
        · simp only [J, hKj, ↓reduceIte] at hnxj
          exact lt_asymm hx0 (neg_pos.mp (hJp_sub j hnxj))
        · simp only [J, hKj, ↓reduceIte] at hnxj
          obtain ⟨y, hyj, hy_eq⟩ := hnxj
          have hyx : y = x := by linarith
          have hj_eq : j = i := hmem_Jp_unique (hyx ▸ hyj)
          exact hKj (hj_eq ▸ hKi)
      · right
        have hnxE : -x ∈ E := mem_iUnion.mpr
          ⟨i, by simp only [J, hKi, ↓reduceIte]; exact ⟨x, hxi, rfl⟩⟩
        refine ⟨hnxE, fun hxE => ?_⟩
        obtain ⟨j, hxj⟩ := mem_iUnion.mp hxE
        by_cases hKj : K j ⊆ frontier Ω
        · simp only [J, hKj, ↓reduceIte] at hxj
          have hj_eq : j = i := hmem_Jp_unique hxj
          exact hKi (hj_eq ▸ hKj)
        · simp only [J, hKj, ↓reduceIte] at hxj
          obtain ⟨y, hyj, hy_eq⟩ := hxj
          have hy_pos : 0 < y := hJp_sub j hyj
          have hneg_pos : 0 < -y := hy_eq.symm ▸ hx0
          linarith
    refine ⟨n, J, hJ_int, hJ_disj, hE_sel, hJ_fr, ?_⟩
    rintro _ ⟨_, ⟨x, hxE, rfl⟩, rfl⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxE
    exact ⟨hG_fr x, hJ_fr i hxi⟩

/-! ### Component Symmetric Maps and Selector Estimate (`\eqref{eq:component-estimate}`) -/

/-- For a bounded analytic Jordan domain `Ω` and a real point `(x₀ : ℂ) ∈ Ω`, the component `V` of
`Ω ∩ conj '' Ω` containing `(x₀ : ℂ)` admits real endpoints `a < b` of `L = V ∩ ℝ` and a symmetric
Carathéodory map `G : ℍ → V` mapping `i ℝ₊` onto `L`. -/
theorem component_exists_symmetric_map {Ω : Set ℂ}
    (hΩ : TauCeti.IsJordanDomain Ω) (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ Ω) :
    let V := connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x₀ : ℂ)
    let L := connectedComponentIn {x : ℝ | (x : ℂ) ∈ Ω} x₀
    ∃ (a b : ℝ) (G : ℂ → ℂ),
      a < b ∧ (a : ℂ) ∈ frontier V ∧ (b : ℂ) ∈ frontier V ∧ L = Set.Ioo a b ∧
      V ⊆ Ω ∩ starRingEnd ℂ '' Ω ∧
      frontier V ⊆ frontier Ω ∪ frontier (starRingEnd ℂ '' Ω) ∧
      ContinuousOn G {z : ℂ | 0 ≤ z.im} ∧
      DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet ∧
      BijOn G UpperHalfPlane.upperHalfPlaneSet V ∧
      BijOn G {z : ℂ | 0 ≤ z.im} (closure V \ {(a : ℂ)}) ∧
      BijOn G {z : ℂ | z.im = 0} (frontier V \ {(a : ℂ)}) ∧
      G 0 = (b : ℂ) ∧
      Tendsto G (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 (a : ℂ)) ∧
      (∀ z : ℂ, 0 ≤ z.im → G (-(starRingEnd ℂ z)) = starRingEnd ℂ (G z)) ∧
      G '' ((fun y : ℝ => (y : ℂ) * Complex.I) '' Set.Ioi 0) = Complex.ofReal '' L := by
  let Ωc : Set ℂ := starRingEnd ℂ '' Ω
  let U : Set ℂ := Ω ∩ Ωc
  let V : Set ℂ := connectedComponentIn U (x₀ : ℂ)
  let L : Set ℝ := connectedComponentIn {x : ℝ | (x : ℂ) ∈ Ω} x₀
  have hV_data := component_isJordanDomain_and_real_slice hΩ hΩ_an hx₀
  have hV : TauCeti.IsJordanDomain V := hV_data.1
  have hVs : Set.MapsTo (starRingEnd ℂ) V V := hV_data.2.1
  have hV_real : {x : ℝ | (x : ℂ) ∈ V} = L := hV_data.2.2.1
  have hV_inter : V ∩ Set.range Complex.ofReal = Complex.ofReal '' L := hV_data.2.2.2
  have hV_sub : V ⊆ U := connectedComponentIn_subset U (x₀ : ℂ)
  have hL_open : IsOpen L := hV_real ▸ hV.isOpen.preimage Complex.continuous_ofReal
  have hL_conn : IsConnected L :=
    hV_real ▸ Complex.isConnected_inter_real_of_isJordanDomain_conj_symm hV hVs
  obtain ⟨R, hR⟩ := hV.isBounded.subset_closedBall (0 : ℂ)
  have hL_bdd : ∀ x ∈ L, |x| ≤ R := fun x hx => by
    have hmem : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) R := hR (hV_real.ge hx)
    simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hmem
  obtain ⟨a, b, hab, hL_Ioo⟩ : ∃ a b : ℝ, a < b ∧ L = Set.Ioo a b := by
    rcases MeasureTheory.isOpen_isConnected_real_eq_interval hL_open hL_conn with
      ⟨a, b, hab, h⟩ | ⟨a, h⟩ | ⟨b, h⟩ | h
    · exact ⟨a, b, hab, h⟩
    · exfalso
      let y : ℝ := max (a + 1) (R + 1)
      have hy : y ∈ L := by rw [h]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hyR := hL_bdd y hy
      have hy_gt : R < y := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith [le_abs_self y]
    · exfalso
      let y : ℝ := min (b - 1) (-R - 1)
      have hy : y ∈ L := by rw [h]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hyR := hL_bdd y hy
      have hy_lt : y < -R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      linarith [neg_le_abs y]
    · exfalso
      have hy : R + 1 ∈ L := by rw [h]; exact trivial
      have hyR := hL_bdd (R + 1) hy
      linarith [le_abs_self (R + 1)]
  have hcl_sub : closure L ⊆ Complex.ofReal ⁻¹' closure V :=
    closure_minimal (fun _ hx => subset_closure (hV_real.ge hx))
      (isClosed_closure.preimage Complex.continuous_ofReal)
  have ha_fr : (a : ℂ) ∈ frontier V := by
    have ha_cl : a ∈ closure L := by
      rw [hL_Ioo, closure_Ioo hab.ne]
      exact left_mem_Icc.mpr hab.le
    have ha_not : (a : ℂ) ∉ V := fun haV => by
      have : a ∈ L := hV_real.subset haV
      rw [hL_Ioo] at this
      exact lt_irrefl a this.1
    rw [hV.isOpen.frontier_eq]
    exact ⟨hcl_sub ha_cl, ha_not⟩
  have hb_fr : (b : ℂ) ∈ frontier V := by
    have hb_cl : b ∈ closure L := by
      rw [hL_Ioo, closure_Ioo hab.ne]
      exact right_mem_Icc.mpr hab.le
    have hb_not : (b : ℂ) ∉ V := fun hbV => by
      have : b ∈ L := hV_real.subset hbV
      rw [hL_Ioo] at this
      exact lt_irrefl b this.2
    rw [hV.isOpen.frontier_eq]
    exact ⟨hcl_sub hb_cl, hb_not⟩
  have hUo : IsOpen U := hΩ.isOpen.inter (Complex.isJordanDomain_conj hΩ).isOpen
  have hV_comp : ∀ ⦃A : Set ℂ⦄, IsConnected A → A ⊆ U → (V ∩ A).Nonempty → A ⊆ V :=
    fun A hAc hAU ⟨y, hyV, hyA⟩ => by
      rw [show V = connectedComponentIn U y from connectedComponentIn_eq hyV]
      exact hAc.isPreconnected.subset_connectedComponentIn hyA hAU
  have hV_fr_disj : Disjoint (frontier V) U := disjoint_left.mpr fun z hzfr hzU => by
    obtain ⟨w, hwC, hwV⟩ :=
      mem_closure_iff.mp hzfr.1 _ hUo.connectedComponentIn (mem_connectedComponentIn hzU)
    exact (hV.isOpen.frontier_eq.subset hzfr).2
      (hV_comp (isConnected_connectedComponentIn_iff.mpr hzU) (connectedComponentIn_subset U z)
        ⟨w, hwV, hwC⟩ (mem_connectedComponentIn hzU))
  have hV_fr_sub : frontier V ⊆ frontier Ω ∪ frontier Ωc :=
    frontier_component_subset_frontier_union_conj hΩ hV_sub hV_fr_disj
  obtain ⟨G, hGc, hGd, hGH, hGcl, hGR, hG0, hGlim, hGsymm, hGim_ray, _⟩ :=
    Complex.exists_symmetric_upperHalfPlane_bijOn_of_isJordanDomain hV hVs hab.ne ha_fr hb_fr
  have him_eq : {z ∈ V | z.im = 0} = Complex.ofReal '' L := by
    rw [← hV_inter]
    ext z
    simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_range, and_congr_right_iff]
    intro _
    exact ⟨fun him => ⟨z.re, Complex.ext rfl him.symm⟩, fun ⟨x, hx⟩ => by rw [← hx]; simp⟩
  exact ⟨a, b, G, hab, ha_fr, hb_fr, hL_Ioo, hV_sub, hV_fr_sub, hGc, hGd, hGH, hGcl, hGR,
    hG0, hGlim, hGsymm, hGim_ray.trans him_eq⟩

/-- **Component selector integral estimate (`\eqref{eq:component-estimate}`)**: given a symmetric
conformal map `G : ℍ → V` and a finite open-interval contact selector `E = ⋃ i, J i` mapped by
`G` into `frontier Ω`, together with a holomorphic extension `f_ext` of `f` across `closure Ω`,
`μH[1] (f '' (ofReal '' L)) = ∫₀^∞ |F'(iy)| dy ≤ (π / 2) ∫_E |F'(x)| dx` and
`∫_E |F'(x)| dx = μH[1] (f_ext '' A)`, where `F = f ∘ G` and `A = G(ofReal '' E)`. -/
theorem component_selector_estimate_of_symmetric_map
    {Ω V : Set ℂ} {L : Set ℝ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    {f f_ext : ℂ → ℂ} {W : Set ℂ} (hf_diff : DifferentiableOn ℂ f Ω)
    (hf_bij : Set.BijOn f Ω (Metric.ball (0 : ℂ) 1))
    (hW_open : IsOpen W) (hW_cl : closure Ω ⊆ W)
    (hf_ext_diff : DifferentiableOn ℂ f_ext W) (hf_ext_eq : Set.EqOn f_ext f Ω)
    (hf_ext_inj : Set.InjOn f_ext (closure Ω))
    (hf_ext_fr : Set.MapsTo f_ext (frontier Ω) (Metric.sphere (0 : ℂ) 1))
    (hVΩ : V ⊆ Ω) {G : ℂ → ℂ}
    (hGc : ContinuousOn G {z : ℂ | 0 ≤ z.im})
    (hGd : DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet)
    (hGH : Set.BijOn G UpperHalfPlane.upperHalfPlaneSet V)
    (hGim : G '' ((fun y : ℝ => (y : ℂ) * Complex.I) '' Set.Ioi 0) = Complex.ofReal '' L)
    (hG_inj : Set.InjOn (fun x : ℝ => G (x : ℂ)) Set.univ)
    {n : ℕ} {J : Fin n → Set ℝ} (hJ : ∀ i, IsOpenInterval (J i))
    (hdisj : Pairwise fun i j => Disjoint (J i) (J j))
    (hEsel : IsContactSelector (⋃ i, J i))
    (hJ_fr : ∀ i, Set.MapsTo (fun x : ℝ => G (x : ℂ)) (J i) (frontier Ω)) :
    let E : Set ℝ := ⋃ i, J i
    let A : Set ℂ := G '' (Complex.ofReal '' E)
    let F : ℂ → ℂ := f ∘ G
    MeasureTheory.Measure.hausdorffMeasure 1 (f '' (Complex.ofReal '' L)) =
        ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv F ((y : ℂ) * Complex.I)‖ₑ ∧
      ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv F ((y : ℂ) * Complex.I)‖ₑ ≤
        ENNReal.ofReal (Real.pi / 2) *
          ∫⁻ x in E,
            ‖limUnder (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)) (deriv F)‖ₑ ∧
      ∫⁻ x in E, ‖limUnder (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)) (deriv F)‖ₑ =
        MeasureTheory.Measure.hausdorffMeasure 1 (f_ext '' A) ∧
      MeasurableSet (f_ext '' A) ∧
      MeasureTheory.Measure.hausdorffMeasure 1 (f '' (Complex.ofReal '' L)) ≤
        ENNReal.ofReal (Real.pi / 2) *
          MeasureTheory.Measure.hausdorffMeasure 1 (f_ext '' A) := by
  classical
  let E : Set ℝ := ⋃ i, J i
  let A : Set ℂ := G '' (Complex.ofReal '' E)
  let F : ℂ → ℂ := f ∘ G
  have hG_maps_Ω : Set.MapsTo G UpperHalfPlane.upperHalfPlaneSet Ω :=
    fun z hz => hVΩ (hGH.mapsTo hz)
  have hF_diff : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet :=
    hf_diff.comp hGd hG_maps_Ω
  have hF_inj : Set.InjOn F UpperHalfPlane.upperHalfPlaneSet :=
    hf_bij.injOn.comp hGH.injOn hG_maps_Ω
  have hF_maps : Set.MapsTo F UpperHalfPlane.upperHalfPlaneSet (Metric.ball (0 : ℂ) 1) :=
    fun z hz => hf_bij.mapsTo (hG_maps_Ω hz)
  have hLHS : MeasureTheory.Measure.hausdorffMeasure 1 (f '' (Complex.ofReal '' L)) =
      ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv F ((y : ℂ) * Complex.I)‖ₑ := by
    have himg : f '' (Complex.ofReal '' L) =
        F '' ((fun y : ℝ => (y : ℂ) * Complex.I) '' Set.Ioi (0 : ℝ)) := by
      rw [← hGim, Set.image_image]
      rfl
    rw [himg]
    exact Complex.hausdorffMeasure_one_image_I_mul_Ioi hF_diff hF_inj
  have hJ_open : ∀ i, IsOpen (J i) := fun i => ((isOpenInterval_iff _).mp (hJ i)).2.1
  have hext_G : ∀ i : Fin n, ∃ (U_i : Set ℂ) (G_i : ℂ → ℂ),
      IsOpen U_i ∧ UpperHalfPlane.upperHalfPlaneSet ∪ Complex.ofReal '' J i ⊆ U_i ∧
      DifferentiableOn ℂ G_i U_i ∧
      Set.EqOn G_i G (UpperHalfPlane.upperHalfPlaneSet ∪ Complex.ofReal '' J i) :=
    fun i => exists_differentiableOn_nhd_interval_of_mapsTo_analytic_frontier
      hΩ hΩ_an hGc hGd hG_maps_Ω (hJ_open i) (hJ_fr i)
  choose U_i G_i hUi_open hUi_sub hGi_diff hGi_eq using hext_G
  let U' : Fin n → Set ℂ := fun i => U_i i ∩ G_i i ⁻¹' W
  let F_loc : Fin n → ℂ → ℂ := fun i z => f_ext (G_i i z)
  have hU'_open : ∀ i, IsOpen (U' i) := fun i =>
    (hGi_diff i).continuousOn.isOpen_inter_preimage (hUi_open i) hW_open
  have hJU' : ∀ i, Complex.ofReal '' J i ⊆ U' i := by
    rintro i _ ⟨x, hx, rfl⟩
    refine ⟨hUi_sub i (Or.inr ⟨x, hx, rfl⟩), ?_⟩
    have hGx : G_i i (x : ℂ) = G (x : ℂ) := hGi_eq i (Or.inr ⟨x, hx, rfl⟩)
    change G_i i (x : ℂ) ∈ W
    rw [hGx]
    exact hW_cl (frontier_subset_closure (hJ_fr i hx))
  have hFi_diff : ∀ i, DifferentiableOn ℂ (F_loc i) (U' i) := fun i =>
    hf_ext_diff.comp ((hGi_diff i).mono Set.inter_subset_left) Set.inter_subset_right
  have hFi_eq : ∀ i, Set.EqOn (F_loc i) F (U' i ∩ UpperHalfPlane.upperHalfPlaneSet) := by
    intro i z hz
    have hGz : G_i i z = G z := hGi_eq i (Or.inl hz.2)
    have hGΩ : G z ∈ Ω := hG_maps_Ω hz.2
    simp only [F_loc, F, Function.comp_apply, hGz]
    exact hf_ext_eq hGΩ
  have hFi_unim : ∀ i (x : ℝ), x ∈ J i → ‖F_loc i (x : ℂ)‖ = 1 := by
    intro i x hx
    have hGx : G_i i (x : ℂ) = G (x : ℂ) := hGi_eq i (Or.inr ⟨x, hx, rfl⟩)
    simp only [F_loc, hGx]
    exact mem_sphere_zero_iff_norm.mp (hf_ext_fr (hJ_fr i hx))
  have hest :
      ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv F ((y : ℂ) * Complex.I)‖ₑ ≤
        ENNReal.ofReal (Real.pi / 2) *
          ∫⁻ x in E,
            ‖limUnder (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)) (deriv F)‖ₑ :=
    contact_selector_estimate hJ hdisj rfl hF_diff hF_inj hF_maps hEsel
      fun i => ⟨U' i, F_loc i, hU'_open i, hJU' i, hFi_diff i, hFi_eq i, hFi_unim i⟩
  have hlim_eq : ∀ i (x : ℝ), x ∈ J i →
      limUnder (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)) (deriv F) =
        deriv (F_loc i) (x : ℂ) := by
    intro i x hx
    have hcont : ContinuousAt (deriv (F_loc i)) (x : ℂ) :=
      (((hFi_diff i).analyticOnNhd (hU'_open i)).deriv (x : ℂ)
        (hJU' i ⟨x, hx, rfl⟩)).continuousAt
    have hev : deriv F =ᶠ[𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)] deriv (F_loc i) := by
      have hopen : IsOpen (U' i ∩ UpperHalfPlane.upperHalfPlaneSet) :=
        (hU'_open i).inter UpperHalfPlane.isOpen_upperHalfPlaneSet
      have hmem : U' i ∩ UpperHalfPlane.upperHalfPlaneSet ∈
          𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ) :=
        Filter.mem_of_superset
          (inter_mem_nhdsWithin UpperHalfPlane.upperHalfPlaneSet
            ((hU'_open i).mem_nhds (hJU' i ⟨x, hx, rfl⟩)))
          fun _ hz => ⟨hz.2, hz.1⟩
      filter_upwards [hmem] with z hz
      exact ((hFi_eq i).symm.eventuallyEq_of_mem (hopen.mem_nhds hz)).deriv_eq
    have hne : (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)).NeBot :=
      Real.nhdsWithin_upperHalfPlaneSet_neBot x
    exact ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm).limUnder_eq
  let B : Fin n → Set ℂ := fun i => f_ext '' (G '' (Complex.ofReal '' J i))
  have hB_eq : ∀ i, B i = F_loc i '' (Complex.ofReal '' J i) := by
    intro i
    ext w
    simp only [B, F_loc, mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(x : ℂ), ⟨x, hx, rfl⟩, by rw [hGi_eq i (Or.inr ⟨x, hx, rfl⟩)]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨G (x : ℂ), ⟨(x : ℂ), ⟨x, hx, rfl⟩, rfl⟩, by rw [hGi_eq i (Or.inr ⟨x, hx, rfl⟩)]⟩
  have hB_meas : ∀ i, MeasurableSet (B i) := by
    intro i
    have himg : B i = (fun x : ℝ => F_loc i (x : ℂ)) '' J i := by
      rw [hB_eq i, Set.image_image]
    rw [himg]
    have hcont : ContinuousOn (fun x : ℝ => F_loc i (x : ℂ)) (J i) :=
      (hFi_diff i).continuousOn.comp Complex.continuous_ofReal.continuousOn
        (Set.mapsTo_iff_image_subset.mpr (hJU' i))
    exact measurableSet_image_of_continuousOn_of_isOpen (hJ_open i) hcont
  have hB_union : f_ext '' A = ⋃ i, B i := by
    simp only [A, E, B, Set.image_iUnion]
  have hA_meas : MeasurableSet (f_ext '' A) := by
    rw [hB_union]
    exact MeasurableSet.iUnion hB_meas
  have hB_disj : Pairwise (Disjoint on B) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun w hwi hwj => ?_
    obtain ⟨_, ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩, hw₁⟩ := hwi
    obtain ⟨_, ⟨_, ⟨x₂, hx₂, rfl⟩, rfl⟩, hw₂⟩ := hwj
    have hG_eq : G (x₁ : ℂ) = G (x₂ : ℂ) :=
      hf_ext_inj (frontier_subset_closure (hJ_fr i hx₁))
        (frontier_subset_closure (hJ_fr j hx₂)) (hw₁.trans hw₂.symm)
    have hx_eq : x₁ = x₂ := hG_inj (mem_univ x₁) (mem_univ x₂) hG_eq
    exact (Set.disjoint_left.mp (hdisj hij)) hx₁ (hx_eq ▸ hx₂)
  have hFi_inj : ∀ i, Set.InjOn (F_loc i) (Complex.ofReal '' J i) := by
    rintro i _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    have h1 : G_i i (x₁ : ℂ) = G (x₁ : ℂ) := hGi_eq i (Or.inr ⟨x₁, hx₁, rfl⟩)
    have h2 : G_i i (x₂ : ℂ) = G (x₂ : ℂ) := hGi_eq i (Or.inr ⟨x₂, hx₂, rfl⟩)
    dsimp only [F_loc] at heq
    rw [h1, h2] at heq
    have hG_eq : G (x₁ : ℂ) = G (x₂ : ℂ) :=
      hf_ext_inj (frontier_subset_closure (hJ_fr i hx₁))
        (frontier_subset_closure (hJ_fr i hx₂)) heq
    exact congrArg Complex.ofReal (hG_inj (mem_univ x₁) (mem_univ x₂) hG_eq)
  have hB_piece : ∀ i,
      ∫⁻ x in J i,
          ‖limUnder (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)) (deriv F)‖ₑ =
        MeasureTheory.Measure.hausdorffMeasure 1 (B i) := by
    intro i
    rw [setLIntegral_congr_fun (hJ_open i).measurableSet fun x hx => by rw [hlim_eq i x hx]]
    rw [hB_eq i]
    exact (Complex.hausdorffMeasure_one_image_ofReal_of_differentiableOn (hJ_open i)
      (hU'_open i) (hJU' i) (hFi_diff i) (hFi_inj i)).symm
  have hRHS :
      ∫⁻ x in E,
          ‖limUnder (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)) (deriv F)‖ₑ =
        MeasureTheory.Measure.hausdorffMeasure 1 (f_ext '' A) := by
    have hJ_meas : ∀ i, MeasurableSet (J i) := fun i => (hJ_open i).measurableSet
    rw [show E = ⋃ i, J i from rfl, lintegral_iUnion hJ_meas hdisj, hB_union,
      measure_iUnion hB_disj hB_meas]
    exact tsum_congr hB_piece
  refine ⟨hLHS, hest, hRHS, hA_meas, ?_⟩
  rw [hLHS, ← hRHS]
  exact hest

/-- Component-level contact selector estimate: for each real-slice component `L` of `Ω ∩ ℝ` with
symmetric Jordan component `V`, there exists a boundary subset `A ⊆ frontier V ∩ frontier Ω` such
that `f_ext '' A` is measurable and `μH[1] (f '' (ofReal '' L)) ≤ (π / 2) * μH[1] (f_ext '' A)`.
-/
theorem component_contact_selector_estimate
    {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    {f f_ext : ℂ → ℂ} {W : Set ℂ} (hf_diff : DifferentiableOn ℂ f Ω)
    (hf_bij : Set.BijOn f Ω (Metric.ball (0 : ℂ) 1))
    (hW_open : IsOpen W) (hW_cl : closure Ω ⊆ W)
    (hf_ext_diff : DifferentiableOn ℂ f_ext W) (hf_ext_eq : Set.EqOn f_ext f Ω)
    (hf_ext_inj : Set.InjOn f_ext (closure Ω))
    (hf_ext_fr : Set.MapsTo f_ext (frontier Ω) (Metric.sphere (0 : ℂ) 1))
    {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ Ω) :
    let V := connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x₀ : ℂ)
    let L := connectedComponentIn {x : ℝ | (x : ℂ) ∈ Ω} x₀
    ∃ A : Set ℂ,
      A ⊆ frontier V ∩ frontier Ω ∧
      MeasurableSet (f_ext '' A) ∧
      MeasureTheory.Measure.hausdorffMeasure 1 (f '' (Complex.ofReal '' L)) ≤
        ENNReal.ofReal (Real.pi / 2) *
          MeasureTheory.Measure.hausdorffMeasure 1 (f_ext '' A) := by
  obtain ⟨_, _, G, _, _, _, _, hV_sub, hV_fr_sub, hGc, hGd, hGH, _, hGR, _, _, hGsymm, hGim⟩ :=
    component_exists_symmetric_map hΩ hΩ_an hx₀
  have hG_fr : ∀ x : ℝ, G (x : ℂ) ∈ frontier (connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω)
      (x₀ : ℂ)) := fun x =>
    (hGR.mapsTo (by simp : (x : ℂ) ∈ {z : ℂ | z.im = 0})).1
  have hG_inj : Set.InjOn (fun x : ℝ => G (x : ℂ)) Set.univ := fun x _ y _ heq =>
    Complex.ofReal_injective (hGR.injOn (by simp : (x : ℂ) ∈ {z : ℂ | z.im = 0})
      (by simp : (y : ℂ) ∈ {z : ℂ | z.im = 0}) heq)
  obtain ⟨n, J, hJ, hdisj, hEsel, hJ_fr, hA_sub⟩ :=
    exists_contactSelector_partition_of_symmetric_map hΩ hΩ_an hV_fr_sub hGc hG_fr hG_inj hGsymm
  have hVΩ : connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x₀ : ℂ) ⊆ Ω :=
    hV_sub.trans Set.inter_subset_left
  obtain ⟨_, _, _, hmeas, hle⟩ :=
    component_selector_estimate_of_symmetric_map hΩ hΩ_an hf_diff hf_bij
      hW_open hW_cl hf_ext_diff hf_ext_eq hf_ext_inj hf_ext_fr hVΩ hGc hGd hGH hGim hG_inj
      hJ hdisj hEsel hJ_fr
  exact ⟨G '' (Complex.ofReal '' ⋃ i, J i), hA_sub, hmeas, hle⟩

/-! ### Boundary Sum and Analytic Jordan Upper Bound (`\eqref{eq:analytic-Jordan}`) -/

/-- **Boundary sum bound**: distinct real-slice components have boundaries meeting in at most one
point, so `f_ext` maps their selected boundary sets `A_k ⊆ frontier V_k ∩ frontier Ω` to
measurable subsets of the unit circle with pairwise intersections of at most one point, and their
one-dimensional Hausdorff measures sum to at most `2π`. -/
theorem boundary_sum_hausdorffMeasure_le_two_pi
    {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    {f_ext : ℂ → ℂ} (hf_ext_inj : Set.InjOn f_ext (closure Ω))
    (hf_ext_fr : Set.MapsTo f_ext (frontier Ω) (Metric.sphere (0 : ℂ) 1))
    {ι : Type*} (s : Finset ι) (x : ι → ℝ) (A : ι → Set ℂ)
    (hx : ∀ k ∈ s, (x k : ℂ) ∈ Ω)
    (hV_inj : ∀ j ∈ s, ∀ k ∈ s, j ≠ k →
      connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x j : ℂ) ≠
        connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x k : ℂ))
    (hA_sub : ∀ k ∈ s,
      A k ⊆ frontier (connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x k : ℂ)) ∩ frontier Ω)
    (hA_meas : ∀ k ∈ s, MeasurableSet (f_ext '' A k)) :
    ∑ k ∈ s, MeasureTheory.Measure.hausdorffMeasure 1 (f_ext '' A k) ≤
      ENNReal.ofReal (2 * Real.pi) := by
  classical
  let V : ι → Set ℂ := fun k => connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x k : ℂ)
  let P : Set ℂ :=
    ⋃ j ∈ s, ⋃ k ∈ s, if j = k then (∅ : Set ℂ) else (f_ext '' A j) ∩ (f_ext '' A k)
  have hP_fin : P.Finite := by
    refine s.finite_toSet.biUnion fun j hj => s.finite_toSet.biUnion fun k hk => ?_
    split_ifs with hjk
    · exact Set.finite_empty
    · have hsep := frontier_inter_subset_real_and_subsingleton hΩ hΩ_an (hx j hj) (hx k hk)
        (hV_inj j hj k hk hjk)
      have hAjk_sub : (A j ∩ A k).Subsingleton := fun z hzj w hwk =>
        hsep.2 ⟨(hA_sub j hj hzj.1).1, (hA_sub k hk hzj.2).1⟩
          ⟨(hA_sub j hj hwk.1).1, (hA_sub k hk hwk.2).1⟩
      have himg_sub : ((f_ext '' A j) ∩ (f_ext '' A k)).Subsingleton := by
        have hsub : (f_ext '' A j) ∩ (f_ext '' A k) ⊆ f_ext '' (A j ∩ A k) := by
          rintro w ⟨⟨u, hu, rfl⟩, ⟨v, hv, hvu⟩⟩
          have huv : u = v := hf_ext_inj
            (frontier_subset_closure (hA_sub j hj hu).2)
            (frontier_subset_closure (hA_sub k hk hv).2) hvu.symm
          exact ⟨u, ⟨hu, huv ▸ hv⟩, rfl⟩
        exact fun w₁ hw₁ w₂ hw₂ => (hAjk_sub.image f_ext) (hsub hw₁) (hsub hw₂)
      exact himg_sub.finite
  have hnull_sing := Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
  have hP_null : MeasureTheory.Measure.hausdorffMeasure 1 P = 0 := hP_fin.measure_zero _
  have hP_meas : MeasurableSet P := hP_fin.measurableSet
  let B : ι → Set ℂ := fun k => (f_ext '' A k) \ P
  have hB_meas : ∀ k ∈ s, MeasurableSet (B k) := fun k hk => (hA_meas k hk).diff hP_meas
  have hB_disj : Set.Pairwise (s : Set ι) (Disjoint on B) := by
    intro j hj k hk hjk
    refine Set.disjoint_left.mpr fun w hwj hwk => hwj.2 ?_
    exact Set.mem_biUnion hj (Set.mem_biUnion hk (by
      simp only [hjk, ↓reduceIte]
      exact ⟨hwj.1, hwk.1⟩))
  have hB_eq : ∀ k ∈ s,
      MeasureTheory.Measure.hausdorffMeasure 1 (B k) =
        MeasureTheory.Measure.hausdorffMeasure 1 (f_ext '' A k) :=
    fun k _ => measure_sdiff_null hP_null
  have hB_sub_sphere : (⋃ k ∈ s, B k) ⊆ Metric.sphere (0 : ℂ) 1 := by
    rintro w hw
    obtain ⟨k, hk, hwk⟩ := Set.mem_iUnion₂.mp hw
    obtain ⟨z, hzA, rfl⟩ := hwk.1
    exact hf_ext_fr (hA_sub k hk hzA).2
  calc
    ∑ k ∈ s, MeasureTheory.Measure.hausdorffMeasure 1 (f_ext '' A k)
        = ∑ k ∈ s, MeasureTheory.Measure.hausdorffMeasure 1 (B k) :=
          Finset.sum_congr rfl fun k hk => (hB_eq k hk).symm
    _ = MeasureTheory.Measure.hausdorffMeasure 1 (⋃ k ∈ s, B k) :=
          (measure_biUnion_finset hB_disj hB_meas).symm
    _ ≤ MeasureTheory.Measure.hausdorffMeasure 1 (Metric.sphere (0 : ℂ) 1) :=
          measure_mono hB_sub_sphere
    _ = ENNReal.ofReal (2 * Real.pi) := hausdorffMeasure_one_sphere_unit

/-- **Analytic Jordan Hayman--Wu upper bound (`\eqref{eq:analytic-Jordan}`)**: for any bounded
analytic Jordan domain `Ω ⊆ ℂ` and any conformal bijection `f : Ω → ball 0 1`, the
one-dimensional Hausdorff measure of `f(Ω ∩ ℝ)` is at most `π²`. -/
theorem analyticJordan_haymanWu_upper_bound {Ω : Set ℂ}
    (hΩ : TauCeti.IsJordanDomain Ω)
    (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f Ω)
    (hf_bij : Set.BijOn f Ω (Metric.ball (0 : ℂ) 1)) :
    MeasureTheory.Measure.hausdorffMeasure 1
      (f '' (Ω ∩ Set.range Complex.ofReal)) ≤ ENNReal.ofReal (Real.pi ^ 2) := by
  classical
  obtain ⟨W, f_ext, hW_open, hW_cl, hf_ext_diff, hf_ext_eq, _, hf_ext_fr, hf_ext_inj⟩ :=
    exists_differentiableOn_nhd_closure_of_isRegularAnalyticCurve hΩ hΩ_an hf_diff hf_bij
  let RΩ : Set ℝ := {y : ℝ | (y : ℂ) ∈ Ω}
  let 𝒞 : Set (Set ℝ) := {C : Set ℝ | ∃ x : ℝ, (x : ℂ) ∈ Ω ∧ C = connectedComponentIn RΩ x}
  have h𝒞_fin : 𝒞.Finite := finite_connectedComponents_inter_real hΩ hΩ_an
  let s : Finset (Set ℝ) := h𝒞_fin.toFinset
  have hs_mem : ∀ L ∈ s, ∃ x : ℝ, (x : ℂ) ∈ Ω ∧ L = connectedComponentIn RΩ x := fun L hL => by
    simpa [s, 𝒞] using h𝒞_fin.mem_toFinset.mp hL
  let x : Set ℝ → ℝ := fun L => if h : L ∈ s then Classical.choose (hs_mem L h) else 0
  have hx : ∀ L ∈ s, (x L : ℂ) ∈ Ω := fun L hL => by
    simp only [x, hL, ↓reduceDIte]
    exact (Classical.choose_spec (hs_mem L hL)).1
  have hL_eq : ∀ L ∈ s, L = connectedComponentIn RΩ (x L) := fun L hL => by
    simp only [x, hL, ↓reduceDIte]
    exact (Classical.choose_spec (hs_mem L hL)).2
  have hcomp : ∀ L : Set ℝ, ∃ A : Set ℂ,
      (L ∈ s →
        A ⊆ frontier (connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x L : ℂ)) ∩ frontier Ω ∧
        MeasurableSet (f_ext '' A) ∧
        MeasureTheory.Measure.hausdorffMeasure 1 (f '' (Complex.ofReal '' L)) ≤
          ENNReal.ofReal (Real.pi / 2) *
            MeasureTheory.Measure.hausdorffMeasure 1 (f_ext '' A)) := by
    intro L
    by_cases hL : L ∈ s
    · obtain ⟨A, hA_sub, hA_meas, hA_le⟩ :=
        component_contact_selector_estimate hΩ hΩ_an hf_diff hf_bij
          hW_open hW_cl hf_ext_diff hf_ext_eq hf_ext_inj hf_ext_fr.mapsTo (hx L hL)
      refine ⟨A, fun _ => ?_⟩
      rw [show connectedComponentIn {y : ℝ | (y : ℂ) ∈ Ω} (x L) = L from (hL_eq L hL).symm]
        at hA_le
      exact ⟨hA_sub, hA_meas, hA_le⟩
    · exact ⟨∅, fun h => absurd h hL⟩
  choose A hA using hcomp
  have hV_inj : ∀ L₁ ∈ s, ∀ L₂ ∈ s, L₁ ≠ L₂ →
      connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x L₁ : ℂ) ≠
        connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x L₂ : ℂ) := by
    intro L₁ hL₁ L₂ hL₂ hne heq
    have h1 := (component_isJordanDomain_and_real_slice hΩ hΩ_an (hx L₁ hL₁)).2.2.1
    have h2 := (component_isJordanDomain_and_real_slice hΩ hΩ_an (hx L₂ hL₂)).2.2.1
    change {y : ℝ | (y : ℂ) ∈ connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x L₁ : ℂ)} =
      connectedComponentIn RΩ (x L₁) at h1
    change {y : ℝ | (y : ℂ) ∈ connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x L₂ : ℂ)} =
      connectedComponentIn RΩ (x L₂) at h2
    rw [heq, h2, ← hL_eq L₂ hL₂] at h1
    rw [← hL_eq L₁ hL₁] at h1
    exact hne h1.symm
  have hsum_le :
      ∑ L ∈ s, MeasureTheory.Measure.hausdorffMeasure 1 (f_ext '' A L) ≤
        ENNReal.ofReal (2 * Real.pi) :=
    boundary_sum_hausdorffMeasure_le_two_pi hΩ hΩ_an hf_ext_inj hf_ext_fr.mapsTo s x A hx hV_inj
      (fun L hL => (hA L hL).1) (fun L hL => (hA L hL).2.1)
  have hslice_eq : Ω ∩ Set.range Complex.ofReal = ⋃ L ∈ s, Complex.ofReal '' L := by
    ext z
    simp only [mem_inter_iff, mem_range, mem_iUnion, mem_image]
    constructor
    · rintro ⟨hzΩ, y, rfl⟩
      have hy_mem : connectedComponentIn RΩ y ∈ s :=
        h𝒞_fin.mem_toFinset.mpr ⟨y, hzΩ, rfl⟩
      exact ⟨connectedComponentIn RΩ y, hy_mem, y, mem_connectedComponentIn hzΩ, rfl⟩
    · rintro ⟨L, hL, y, hyL, rfl⟩
      have hyΩ : (y : ℂ) ∈ Ω := by
        rw [hL_eq L hL] at hyL
        exact connectedComponentIn_subset RΩ (x L) hyL
      exact ⟨hyΩ, y, rfl⟩
  have himg_eq : f '' (Ω ∩ Set.range Complex.ofReal) = ⋃ L ∈ s, f '' (Complex.ofReal '' L) := by
    rw [hslice_eq, Set.image_iUnion₂]
  calc
    MeasureTheory.Measure.hausdorffMeasure 1 (f '' (Ω ∩ Set.range Complex.ofReal))
        = MeasureTheory.Measure.hausdorffMeasure 1 (⋃ L ∈ s, f '' (Complex.ofReal '' L)) := by
          rw [himg_eq]
    _ ≤ ∑ L ∈ s, MeasureTheory.Measure.hausdorffMeasure 1 (f '' (Complex.ofReal '' L)) :=
          measure_biUnion_finset_le s fun L => f '' (Complex.ofReal '' L)
    _ ≤ ∑ L ∈ s, ENNReal.ofReal (Real.pi / 2) *
          MeasureTheory.Measure.hausdorffMeasure 1 (f_ext '' A L) :=
          Finset.sum_le_sum fun L hL => (hA L hL).2.2
    _ = ENNReal.ofReal (Real.pi / 2) *
          ∑ L ∈ s, MeasureTheory.Measure.hausdorffMeasure 1 (f_ext '' A L) := by
          rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (Real.pi / 2) * ENNReal.ofReal (2 * Real.pi) := by gcongr
    _ = ENNReal.ofReal (Real.pi ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring

end Papers.arxiv_2608_12844

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Bolte, Edouard Pauwels, Cheik
   Traoré, "The adjoint state method for parametric definable optimization without smoothness
   or uniqueness", arXiv:2603.26503, https://arxiv.org/abs/2603.26503. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2603_26503.Defs

import PaperLib.Analysis.AnalyticOMinimality.CellDecomposition
import PaperLib.Analysis.AnalyticOMinimality.CellGeometry
import PaperLib.Analysis.AnalyticOMinimality.SmoothCell
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Lebesgue Nullity of Definable Sets with Empty Interior

Proves that every o-minimal definable set with empty interior has Lebesgue / additive Haar measure
zero, both in `Fin d → ℝ` and transported along any continuous linear equivalence
`e : E ≃L[ℝ] (Fin d → ℝ)` for `arXiv:2603.26503` (2026-04-22 snapshot) under standard Lean axioms.

## Main declarations

- `volume_eq_zero_of_isDefinable_interior_empty`: Lebesgue measure zero for definable subsets of
  `Fin d → ℝ` with empty interior.
- `volume_eq_zero_of_isDefinableIn_interior_empty`: additive Haar measure zero for `IsDefinableIn`
  subsets with empty interior.

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Definition 3.4 (`paper.tex:639–643`), supporting Theorem 4.9 (`paper.tex:833–845`) and
    Proposition 4.11 (`paper.tex:931–939`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise NNReal ENNReal

namespace Papers.arxiv_2603_26503

section DefinableNullity

private lemma volume_eq_zero_of_isSmoothCell_dim_lt {O : Real.OMinimalStructure} :
    ∀ {d : ℕ} {τ : Real.OMinimalStructure.CellType d} {C : Set (Fin d → ℝ)},
      O.IsSmoothCell 0 τ C → τ.dim < d → volume C = 0
  | _, _, _, .nil, hlt => by simp at hlt
  | n + 1, _, _, @Real.OMinimalStructure.IsSmoothCell.graph _ _ _ τ B f hB hf, _ => by
    obtain ⟨_, g, hg_cd, hfg⟩ := hf
    let U' : Set (Fin n → ℝ) := τ.openProj ⁻¹' (τ.openProj '' B)
    have hU'_open : IsOpen U' := hB.isOpen_openProj_image.preimage τ.continuous_openProj
    let φ : (Fin n → ℝ) → ℝ := fun x ↦ g (τ.openProj x)
    have hφ_cont : ContinuousOn φ U' := by
      have hg0 : ContinuousOn g (τ.openProj '' B) := by
        simpa only [Nat.cast_zero] using contDiffOn_zero.mp hg_cd
      exact hg0.comp τ.continuous_openProj.continuousOn fun _ hx ↦ hx
    let e_last := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    let M_G : Set (ℝ × (Fin n → ℝ)) := {p | p.2 ∈ U' ∧ p.1 - φ p.2 = 0}
    have hMG_meas : MeasurableSet M_G := by
      have hV_open : IsOpen ((Set.univ : Set ℝ) ×ˢ U') := isOpen_univ.prod hU'_open
      have hsub_cont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ p.1 - φ p.2)
          ((Set.univ : Set ℝ) ×ˢ U') :=
        continuousOn_fst.sub (hφ_cont.comp continuousOn_snd fun _ hp ↦ hp.2)
      obtain ⟨K, hK_closed, hK_eq⟩ :=
        continuousOn_iff_isClosed.mp hsub_cont ({0} : Set ℝ) isClosed_singleton
      have heq : M_G = K ∩ ((Set.univ : Set ℝ) ×ˢ U') := by
        rw [← hK_eq]
        ext p; simp [M_G, and_comm]
      rw [heq]
      exact hK_closed.measurableSet.inter hV_open.measurableSet
    have hMG_zero : (volume.prod volume) M_G = 0 := by
      rw [Measure.prod_apply_symm hMG_meas]
      have hslice : ∀ x : Fin n → ℝ, volume ((fun t ↦ (t, x)) ⁻¹' M_G) = 0 := fun x ↦ by
        have hsub : ((fun t ↦ (t, x)) ⁻¹' M_G) ⊆ {φ x} := fun t ht ↦
          Set.mem_singleton_iff.mpr (sub_eq_zero.mp ht.2)
        exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq Real.volume_singleton)
      simp_rw [hslice]
      exact MeasureTheory.lintegral_zero
    have hpre_sub : {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)} ⊆
        e_last ⁻¹' M_G := by
      intro z ⟨hzB, hzf⟩
      have h2 : (e_last z).2 = Fin.init z := funext fun i ↦ by
        simp [e_last, Fin.init]
      have h1 : (e_last z).1 = z (Fin.last n) := rfl
      exact ⟨⟨Fin.init z, hzB, h2.symm ▸ rfl⟩,
        by rw [h1, h2, hzf, hfg (Fin.init z) hzB, sub_self]⟩
    have hpre_zero : volume (e_last ⁻¹' M_G) = 0 := by
      rw [hmp.measure_preimage hMG_meas.nullMeasurableSet]
      exact hMG_zero
    exact measure_mono_null hpre_sub hpre_zero
  | n + 1, _, _, @Real.OMinimalStructure.IsSmoothCell.bandOpen _ _ _ τ B hB, hlt => by
    have hdim : τ.dim < n := Nat.lt_of_succ_lt_succ hlt
    obtain ⟨N, hBN, hN_meas, hN_zero⟩ :=
      exists_measurable_superset_of_null (volume_eq_zero_of_isSmoothCell_dim_lt hB hdim)
    let e_last := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hpre_sub : {z : Fin (n + 1) → ℝ | Fin.init z ∈ B} ⊆ e_last ⁻¹' ((Set.univ : Set ℝ) ×ˢ N) :=
      fun z hz ↦ ⟨trivial, hBN (by simpa [e_last, Fin.init] using hz)⟩
    have hprod_meas : MeasurableSet ((Set.univ : Set ℝ) ×ˢ N) := MeasurableSet.univ.prod hN_meas
    have hpre_zero : volume (e_last ⁻¹' ((Set.univ : Set ℝ) ×ˢ N)) = 0 := by
      rw [hmp.measure_preimage hprod_meas.nullMeasurableSet,
        Measure.volume_eq_prod ℝ (Fin n → ℝ), Measure.prod_prod, hN_zero, mul_zero]
    exact measure_mono_null hpre_sub hpre_zero
  | n + 1, _, _, @Real.OMinimalStructure.IsSmoothCell.bandLower _ _ _ τ B f hB _, hlt => by
    have hdim : τ.dim < n := Nat.lt_of_succ_lt_succ hlt
    obtain ⟨N, hBN, hN_meas, hN_zero⟩ :=
      exists_measurable_superset_of_null (volume_eq_zero_of_isSmoothCell_dim_lt hB hdim)
    let e_last := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hpre_sub : {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n)} ⊆
        e_last ⁻¹' ((Set.univ : Set ℝ) ×ˢ N) :=
      fun z hz ↦ ⟨trivial, hBN (by simpa [e_last, Fin.init] using hz.1)⟩
    have hprod_meas : MeasurableSet ((Set.univ : Set ℝ) ×ˢ N) := MeasurableSet.univ.prod hN_meas
    have hpre_zero : volume (e_last ⁻¹' ((Set.univ : Set ℝ) ×ˢ N)) = 0 := by
      rw [hmp.measure_preimage hprod_meas.nullMeasurableSet,
        Measure.volume_eq_prod ℝ (Fin n → ℝ), Measure.prod_prod, hN_zero, mul_zero]
    exact measure_mono_null hpre_sub hpre_zero
  | n + 1, _, _, @Real.OMinimalStructure.IsSmoothCell.bandUpper _ _ _ τ B g hB _, hlt => by
    have hdim : τ.dim < n := Nat.lt_of_succ_lt_succ hlt
    obtain ⟨N, hBN, hN_meas, hN_zero⟩ :=
      exists_measurable_superset_of_null (volume_eq_zero_of_isSmoothCell_dim_lt hB hdim)
    let e_last := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hpre_sub : {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) < g (Fin.init z)} ⊆
        e_last ⁻¹' ((Set.univ : Set ℝ) ×ˢ N) :=
      fun z hz ↦ ⟨trivial, hBN (by simpa [e_last, Fin.init] using hz.1)⟩
    have hprod_meas : MeasurableSet ((Set.univ : Set ℝ) ×ˢ N) := MeasurableSet.univ.prod hN_meas
    have hpre_zero : volume (e_last ⁻¹' ((Set.univ : Set ℝ) ×ˢ N)) = 0 := by
      rw [hmp.measure_preimage hprod_meas.nullMeasurableSet,
        Measure.volume_eq_prod ℝ (Fin n → ℝ), Measure.prod_prod, hN_zero, mul_zero]
    exact measure_mono_null hpre_sub hpre_zero
  | n + 1, _, _, @Real.OMinimalStructure.IsSmoothCell.bandBounded _ _ _ τ B f g hB _ _ _, hlt => by
    have hdim : τ.dim < n := Nat.lt_of_succ_lt_succ hlt
    obtain ⟨N, hBN, hN_meas, hN_zero⟩ :=
      exists_measurable_superset_of_null (volume_eq_zero_of_isSmoothCell_dim_lt hB hdim)
    let e_last := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hpre_sub : {z : Fin (n + 1) → ℝ |
        Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n) ∧ z (Fin.last n) < g (Fin.init z)} ⊆
        e_last ⁻¹' ((Set.univ : Set ℝ) ×ˢ N) :=
      fun z hz ↦ ⟨trivial, hBN (by simpa [e_last, Fin.init] using hz.1)⟩
    have hprod_meas : MeasurableSet ((Set.univ : Set ℝ) ×ˢ N) := MeasurableSet.univ.prod hN_meas
    have hpre_zero : volume (e_last ⁻¹' ((Set.univ : Set ℝ) ×ˢ N)) = 0 := by
      rw [hmp.measure_preimage hprod_meas.nullMeasurableSet,
        Measure.volume_eq_prod ℝ (Fin n → ℝ), Measure.prod_prod, hN_zero, mul_zero]
    exact measure_mono_null hpre_sub hpre_zero
termination_by d _ => d

/-- Every definable set `A ⊆ Fin d → ℝ` with empty interior has Lebesgue measure zero. -/
theorem volume_eq_zero_of_isDefinable_interior_empty {O : Real.OMinimalStructure} {d : ℕ}
    {A : Set (Fin d → ℝ)} (hA : O.IsDefinable A) (hint : interior A = ∅) :
    volume A = 0 := by
  classical
  obtain ⟨𝒟, ⟨hcells, _, hcov⟩, hcompat⟩ :=
    O.exists_cellPartition_zero {A} fun X hX ↦ by
      rw [Finset.mem_singleton] at hX; subst hX; exact hA
  have hsub : A ⊆ ⋃ C ∈ 𝒟.filter (fun C ↦ C ⊆ A), C := by
    intro x hx
    have hx_univ : x ∈ ⋃ C ∈ 𝒟, C := hcov ▸ Set.mem_univ x
    obtain ⟨C, hC_mem, hxC⟩ := Set.mem_iUnion₂.mp hx_univ
    rcases hcompat C hC_mem A (Finset.mem_singleton_self A) with hCA | hdisj
    · exact Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC_mem, hCA⟩, hxC⟩
    · exact absurd hx (Set.disjoint_left.mp hdisj hxC)
  refine measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr ?_)
  intro C hC_filt
  obtain ⟨hC_mem, hCA⟩ := Finset.mem_filter.mp hC_filt
  obtain ⟨τ, hC_cell⟩ := hcells C hC_mem
  have hlt : τ.dim < d := by
    refine (τ.dim_le).lt_of_ne fun heq ↦ ?_
    have hopen := hC_cell.isOpen_of_dim_eq heq
    obtain ⟨x₀, hx₀⟩ := hC_cell.nonempty
    have hx₀_int : x₀ ∈ interior A := interior_maximal hCA hopen hx₀
    rw [hint] at hx₀_int
    exact hx₀_int
  exact volume_eq_zero_of_isSmoothCell_dim_lt hC_cell hlt

/-- Transported form of `volume_eq_zero_of_isDefinable_interior_empty` along
`e : E ≃L[ℝ] (Fin d → ℝ)` for any finite-dimensional real normed space `E` carrying an additive
Haar `volume` measure. -/
theorem volume_eq_zero_of_isDefinableIn_interior_empty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {O : Real.OMinimalStructure} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) {S : Set E} (hS : IsDefinableIn O e S) (hint : interior S = ∅) :
    volume S = 0 := by
  rw [isDefinableIn_iff] at hS
  have hint_img : interior (e '' S) = ∅ := by
    change interior (e.toHomeomorph '' S) = ∅
    rw [← e.toHomeomorph.image_interior, hint, Set.image_empty]
  have hvol_img : volume (e '' S) = 0 :=
    volume_eq_zero_of_isDefinable_interior_empty hS hint_img
  let b : Module.Basis (Fin d) ℝ E := (Pi.basisFun ℝ (Fin d)).map e.symm.toLinearEquiv
  have hmap : b.addHaar = Measure.map e.symm volume := by
    have hm := (Pi.basisFun ℝ (Fin d)).map_addHaar e.symm
    have hpi : (Pi.basisFun ℝ (Fin d)).addHaar = volume := by
      rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun,
        addHaarMeasure_eq_volume_pi]
    rw [hpi] at hm
    exact hm.symm
  have hvol_eq : (volume : Measure E) = (volume (b.parallelepiped : Set E)) • b.addHaar := by
    simpa [Module.Basis.addHaar_def] using Measure.addHaarMeasure_unique volume b.parallelepiped
  have hmap_me : Measure.map (⇑e.symm) volume =
      Measure.map (⇑e.symm.toHomeomorph.toMeasurableEquiv) volume := rfl
  rw [hvol_eq, hmap, smul_apply, smul_eq_mul, hmap_me, MeasurableEquiv.map_apply]
  have hpre : e.symm.toHomeomorph.toMeasurableEquiv ⁻¹' S = e '' S := by
    ext u
    simp only [Set.mem_preimage, Homeomorph.toMeasurableEquiv_coe,
      ContinuousLinearEquiv.coe_toHomeomorph, Set.mem_image]
    exact ⟨fun h ↦ ⟨e.symm u, h, e.apply_symm_apply u⟩,
      fun ⟨x, hx, hxu⟩ ↦ by simpa [← hxu] using hx⟩
  rw [hpre, hvol_img, mul_zero]

end DefinableNullity

end Papers.arxiv_2603_26503

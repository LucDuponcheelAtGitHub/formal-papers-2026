module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muskan Khaneja, Prasant Singh, "Minimum
   Schubert Codewords and Second-Minimum Grassmann Codewords", arXiv:2609.04916 (v2),
   https://arxiv.org/abs/2609.04916v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_04916.SchubertClassification
public import Papers.arxiv_2609_04916.DecomposableSums
public import Papers.arxiv_2609_04916.BivectorRank
public import Papers.arxiv_2609_04916.GrassmannSecondMinDattaDutta

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.LinearIndependent.Fin

/-!
# Helpers for Second-Minimum Weight Grassmann Codewords

This module formalizes the remaining Section 4 helper results for the classification and
enumeration of second-minimum weight codewords of $C(\ell, m)$ in Muskan Khaneja and Prasant
Singh, *Minimum Schubert Codewords and Second-Minimum Grassmann Codewords* (`arXiv:2609.04916v2`):

1. **Flag extension and $\ker(\mathrm{Ev}_\theta)$ characterization**:
   `exists_partialFlag_secondMinSeq_zero_eq` and
   `exists_wedge_eq_of_schubertEval_secondMinSeq_eq_zero`.
2. **Symplectic calculation in $C(2, 4)$**:
   `hammingNorm_grassmannEval_bivectorRank_four_dim_four` and
   `bivectorRank_eq_four_of_second_min_dim_four`.
3. **Datta–Dutta Theorem 4.10**: `no_grassmannEval_weight_between_min_and_second_min` and
   `exists_hyperplane_min_weight_of_second_min`.
4. **Lemma 4.2 (`d`)**: `annihilatorSubspace_wedge_bivectorRank_four` and
   `isDecomposable_wedgeVec_of_bivectorRank_four_iff`.

## Main declarations

- `Papers.arxiv_2609_04916.exists_partialFlag_secondMinSeq_zero_eq`
- `Papers.arxiv_2609_04916.exists_wedge_eq_of_schubertEval_secondMinSeq_eq_zero`
- `Papers.arxiv_2609_04916.hammingNorm_grassmannEval_bivectorRank_four_dim_four`
- `Papers.arxiv_2609_04916.bivectorRank_eq_four_of_second_min_dim_four`
- `Papers.arxiv_2609_04916.no_grassmannEval_weight_between_min_and_second_min`
- `Papers.arxiv_2609_04916.exists_hyperplane_min_weight_of_second_min`
- `Papers.arxiv_2609_04916.annihilatorSubspace_wedge_bivectorRank_four`
- `Papers.arxiv_2609_04916.isDecomposable_wedgeVec_of_bivectorRank_four_iff`

## Source correspondence

- Section 4 (`main.tex`, lines 518–735): $\ker(\mathrm{Ev}_\theta)$
  characterization, $C(2, 4)$ symplectic weight, Datta–Dutta Theorem 4.10, and Lemma `d`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators Papers.arxiv_2609_04916

section FlagAndKernelSecondMin

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma coe_linearEquiv_ofEq_exteriorPower {k₁ k₂ : ℕ} (hk : k₁ = k₂) (w : ⋀[F]^k₁ V) :
    ((LinearEquiv.ofEq (⋀[F]^k₁ V) (⋀[F]^k₂ V) (congrArg (⋀[F]^· V) hk) w : ⋀[F]^k₂ V) :
      ExteriorAlgebra F V) = (w : ExteriorAlgebra F V) := by
  subst hk; rfl

private lemma isDecomposable_ofEq_iff {k₁ k₂ : ℕ} (hk : k₁ = k₂) (w : ⋀[F]^k₁ V) :
    IsDecomposable (LinearEquiv.ofEq (⋀[F]^k₁ V) (⋀[F]^k₂ V) (congrArg (⋀[F]^· V) hk) w) ↔
      IsDecomposable w := by
  subst hk; rfl

private lemma exists_basis_extending_subspace [FiniteDimensional F V]
    {k m : ℕ} (hk : k ≤ m) (hdim : Module.finrank F V = m)
    (A₀ : Submodule F V) (bA : Module.Basis (Fin k) F A₀) :
    ∃ e : Module.Basis (Fin m) F V, ∀ j : Fin k, e ⟨j.1, by omega⟩ = A₀.subtype (bA j) := by
  have hA₀ : Module.finrank F A₀ = k := by
    rw [Module.finrank_eq_card_basis bA, Fintype.card_fin]
  obtain ⟨C, hAC⟩ := Submodule.exists_isCompl A₀
  have hdimC : Module.finrank F C = m - k := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq A₀ C
    rw [hAC.sup_eq_top, hAC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdim, hA₀] at hmod
    omega
  let bC : Module.Basis (Fin (m - k)) F C := Module.finBasisOfFinrankEq F C hdimC
  let eqv := finSumFinEquiv.trans (finCongr (by omega : k + (m - k) = m))
  let e : Module.Basis (Fin m) F V :=
    ((bA.prod bC).map (Submodule.prodEquivOfIsCompl A₀ C hAC)).reindex eqv
  refine ⟨e, fun j ↦ ?_⟩
  have hinv : eqv.symm ⟨j.1, by omega⟩ = Sum.inl j := by
    rw [Equiv.symm_trans_apply]
    exact finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
  simp only [e, Module.Basis.reindex_apply, Module.Basis.map_apply, hinv,
    Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, Submodule.prodEquivOfIsCompl]
  exact add_zero _

private noncomputable def basisPartialFlag [FiniteDimensional F V] {ℓ m : ℕ}
    (e : Module.Basis (Fin m) F V) (θ : DimensionSeq ℓ m) : PartialFlag F V θ where
  subspace i := Submodule.span F (e '' {j : Fin m | j.1 < θ i})
  finiteDimensional := inferInstance
  mono _ _ hij := Submodule.span_mono (Set.image_mono fun _ hr ↦
    lt_of_lt_of_le hr (θ.strictMono.monotone hij))
  finrank_subspace i := by
    let f : Fin (θ i) → Fin m := fun r ↦ ⟨r.1, lt_of_lt_of_le r.2 (θ.le_m i)⟩
    have hrange : Set.range (e ∘ f) = e '' {j : Fin m | j.1 < θ i} := by
      ext x; simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨f r, r.2, hr⟩, fun ⟨j, hj, hje⟩ ↦ ⟨⟨j.1, hj⟩, hje⟩⟩
    rw [← hrange, finrank_span_eq_card (e.linearIndependent.comp f fun _ _ h ↦
      Fin.ext (Fin.mk.inj h)), Fintype.card_fin]

/-- Any $(m - \ell - 1)$-dimensional subspace $A_1 \le V$ extends to a partial flag adapted to
`DimensionSeq.secondMinSeq ℓ m hℓ hm` with initial subspace $A_1$. -/
theorem exists_partialFlag_secondMinSeq_zero_eq [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m) (hdim : Module.finrank F V = m)
    (A₀ : Submodule F V) (hA₀ : Module.finrank F A₀ = m - ℓ - 1) :
    ∃ A : PartialFlag F V (DimensionSeq.secondMinSeq ℓ m hℓ hm),
      A.subspace ⟨0, by omega⟩ = A₀ := by
  classical
  let bA : Module.Basis (Fin (m - ℓ - 1)) F A₀ := Module.finBasisOfFinrankEq F A₀ hA₀
  obtain ⟨e, he_left⟩ := exists_basis_extending_subspace (by omega : m - ℓ - 1 ≤ m) hdim A₀ bA
  refine ⟨basisPartialFlag e (DimensionSeq.secondMinSeq ℓ m hℓ hm), ?_⟩
  change Submodule.span F
    (e '' {j : Fin m | j.1 < DimensionSeq.secondMinSeq ℓ m hℓ hm ⟨0, by omega⟩}) = A₀
  rw [DimensionSeq.secondMinSeq_apply]
  simp only [↓reduceIte]
  have himg : e '' {j : Fin m | j.1 < m - ℓ - 1} = Set.range (A₀.subtype ∘ bA) := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Function.comp_apply]
    refine ⟨fun ⟨j, hj, hje⟩ ↦ ⟨⟨j.1, hj⟩, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨⟨r.1, by omega⟩, r.2, ?_⟩⟩
    · rw [← he_left ⟨j.1, hj⟩]; exact hje
    · rw [he_left r]; exact hr
  rw [himg, Set.range_comp, ← Submodule.map_span, bA.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- **Kernel of $\mathrm{Ev}_\theta$**: if $A$ is a partial flag adapted to
`DimensionSeq.secondMinSeq ℓ m hℓ hm`, $h \in \ker(\mathrm{Ev}_\theta)$, and
$v_1, \dots, v_{m - \ell - 1}$ is a basis of $A_1$, then
$h = v_1 \wedge \dots \wedge v_{m - \ell - 1} \wedge y$ for some $y \in V$. -/
theorem exists_wedge_eq_of_schubertEval_secondMinSeq_eq_zero [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m)
    (A : PartialFlag F V (DimensionSeq.secondMinSeq ℓ m hℓ hm))
    (b : Module.Basis (Fin m) F V) {h : ⋀[F]^(m - ℓ) V}
    (hh : schubertEval A b (by omega) h = 0)
    {v : Fin (m - ℓ - 1) → V} (hv : LinearIndependent F v)
    (hvA : ∀ i : Fin (m - ℓ - 1), v i ∈ A.subspace ⟨0, by omega⟩) :
    ∃ y : V,
      h = LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
        (wedgeVec (exteriorPower.ιMulti F (m - ℓ - 1) v) y) := by
  classical
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  set A₀ := A.subspace ⟨0, by omega⟩
  have hdimA₀ : Module.finrank F A₀ = m - ℓ - 1 := by
    rw [A.finrank_subspace, DimensionSeq.secondMinSeq_apply]; simp
  have hspan_v : Submodule.span F (Set.range v) = A₀ := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hvA)) ?_
    rw [finrank_span_eq_card hv, Fintype.card_fin, hdimA₀]
  let bA : Module.Basis (Fin (m - ℓ - 1)) F A₀ :=
    (Module.Basis.span hv).map (LinearEquiv.ofEq _ _ hspan_v)
  have hbA_coe : ∀ j : Fin (m - ℓ - 1), (bA j : V) = v j := fun j ↦ by
    simp [bA, Module.Basis.span_apply]
  obtain ⟨e, he_left'⟩ := exists_basis_extending_subspace (by omega : m - ℓ - 1 ≤ m) hdimV A₀ bA
  have he_left : ∀ j : Fin (m - ℓ - 1), e ⟨j.1, by omega⟩ = v j := fun j ↦
    (he_left' j).trans (hbA_coe j)
  let vol : ⋀[F]^(Module.finrank F V) V ≃ₗ[F] F :=
    (LinearEquiv.ofEq (⋀[F]^(Module.finrank F V) V) (⋀[F]^m V)
      (congrArg (⋀[F]^· V) hdimV)).trans b.exteriorPowerTopEquiv
  have hdeg : m - ℓ + ℓ = m := by omega
  have hvol : ∀ {k : ℕ} (hk : k = m),
      ((LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hk)).trans b.exteriorPowerTopEquiv).toLinearMap =
        (hk ▸ (b.exteriorPowerTopEquiv : ⋀[F]^m V →ₗ[F] F)) := by
    rintro k rfl; rfl
  have hpair : evalOnBasis b (by omega : ℓ ≤ m) =
      exteriorPower.wedgePairing vol (hdeg.trans hdimV.symm) := by
    rw [exteriorPower.wedgePairing_eq_compr₂_of_finrank_eq m hdimV hdeg b.exteriorPowerTopEquiv,
      evalOnBasis_def, hvol hdeg]
  have hvol_top_ne : vol e.topVector ≠ 0 := by
    rw [e.topVector_eq_ιMulti hdimV]
    intro h0
    have htop0 : exteriorPower.ιMulti F (Module.finrank F V) (e ∘ finCongr hdimV) = 0 :=
      vol.injective (h0.trans (map_zero vol).symm)
    exact ((exteriorPower.ιMulti_ne_zero_iff _).mpr
      (e.linearIndependent.comp _ (finCongr hdimV).injective)) htop0
  let S₀ : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < m - ℓ - 1)
  have hS₀_card : S₀.card = m - ℓ - 1 := by
    have hmap : S₀ = Finset.univ.map ⟨fun r : Fin (m - ℓ - 1) ↦ ⟨r.1, by omega⟩,
        fun _ _ hr ↦ Fin.ext (Fin.mk.inj hr)⟩ := by
      ext i
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hrepr_zero : ∀ S : Set.powersetCard (Fin m) (m - ℓ), ¬ S₀ ⊆ S.val →
      (e.exteriorPower (m - ℓ)).repr h S = 0 := by
    intro S hnot
    obtain ⟨i₀, hi₀S₀, hi₀S⟩ := Finset.not_subset.mp hnot
    have hi₀_lt : i₀.1 < m - ℓ - 1 := (Finset.mem_filter.mp hi₀S₀).2
    let T_fin : Finset (Fin m) := S.valᶜ
    have hT_card : T_fin.card = ℓ := by
      rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.mem_iff.mp S.2]; omega
    let T : Set.powersetCard (Fin m) ℓ := ⟨T_fin, Set.powersetCard.mem_iff.mpr hT_card⟩
    let u : Fin ℓ → V := e ∘ Set.powersetCard.ofFinEmbEquiv.symm T
    have hu : LinearIndependent F u :=
      e.linearIndependent.comp _ (Set.powersetCard.ofFinEmbEquiv.symm T).injective
    let L : Grassmannian F ℓ V :=
      ⟨Submodule.span F (Set.range u), inferInstance,
        (finrank_span_eq_card hu).trans (Fintype.card_fin ℓ)⟩
    have hei₀_mem_L : e i₀ ∈ L.submodule := by
      have hi₀T : i₀ ∈ T.val := Finset.mem_compl.mpr hi₀S
      obtain ⟨r, hr⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T i₀).mpr hi₀T
      exact Submodule.subset_span ⟨r, by simp [u, hr]⟩
    have hei₀_mem_A₀ : e i₀ ∈ A₀ := by
      have h1 : e ⟨i₀.1, by omega⟩ = v ⟨i₀.1, hi₀_lt⟩ := he_left ⟨i₀.1, hi₀_lt⟩
      change e i₀ ∈ A₀
      rw [show i₀ = ⟨i₀.1, by omega⟩ from Fin.ext rfl, h1]
      exact hvA ⟨i₀.1, hi₀_lt⟩
    have hL_schub : L ∈ schubertVariety A := by
      rw [mem_schubertVariety_secondMinSeq_iff hℓ hm hdimV A L]
      intro hbot
      have h0 : e i₀ = 0 := (Submodule.mem_bot F).mp (hbot ▸ ⟨hei₀_mem_L, hei₀_mem_A₀⟩)
      exact e.ne_zero i₀ h0
    have heval0 : evalOnBasis b (by omega : ℓ ≤ m) h (pluckerRep L) = 0 := by
      have h1 := congrFun hh ⟨L, hL_schub⟩
      simpa [schubertEval_apply] using h1
    obtain ⟨c, hc_eq, hc_ne⟩ :=
      exists_smul_pluckerRep_of_mem L (fun i ↦ Submodule.subset_span ⟨i, rfl⟩)
    have heT_eval0 : evalOnBasis b (by omega : ℓ ≤ m) h (e.exteriorPower ℓ T) = 0 := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      change evalOnBasis b (by omega : ℓ ≤ m) h (exteriorPower.ιMulti F ℓ u) = 0
      rw [hc_eq, map_smul, heval0, smul_zero]
    rw [hpair, ← (e.exteriorPower (m - ℓ)).sum_repr h, map_sum, LinearMap.sum_apply] at heT_eval0
    have hterm : ∀ s : Set.powersetCard (Fin m) (m - ℓ),
        exteriorPower.wedgePairing vol (hdeg.trans hdimV.symm)
            ((e.exteriorPower (m - ℓ)).repr h s • e.exteriorPower (m - ℓ) s)
            (e.exteriorPower ℓ T) =
          if s = S then
            ((e.exteriorPower (m - ℓ)).repr h S * ((Set.powersetCard.sign S : ℤ) : F)) *
              vol e.topVector
          else 0 := fun s ↦ by
      rw [map_smul, LinearMap.smul_apply, exteriorPower.wedgePairing_exteriorPower_apply]
      have hdisj : Disjoint s.val T.val ↔ s = S := by
        refine ⟨fun hd ↦ Subtype.ext (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_),
          fun heq ↦ ?_⟩
        · by_contra hxS
          exact Finset.disjoint_right.mp hd (Finset.mem_compl.mpr hxS) hx
        · rw [Set.powersetCard.mem_iff.mp S.2, Set.powersetCard.mem_iff.mp s.2]
        · rw [heq]; exact disjoint_compl_right
      by_cases hs : s = S
      · subst hs
        have hdisj' : Disjoint s.val T.val := hdisj.mpr rfl
        simp only [hdisj', ↓reduceIte, smul_eq_mul, Units.smul_def, zsmul_eq_mul]
        ring
      · have hnot' : ¬ Disjoint s.val T.val := mt hdisj.mp hs
        simp only [hnot', hs, ↓reduceIte, smul_zero]
    simp only [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, mul_eq_zero] at heT_eval0
    rcases heT_eval0 with (h0 | hsign) | htop
    · exact h0
    · rcases Int.units_eq_one_or (Set.powersetCard.sign S) with hs | hs <;>
        simp [hs] at hsign
    · exact (hvol_top_ne htop).elim
  have hS_elem : ∀ S : Set.powersetCard (Fin m) (m - ℓ), S₀ ⊆ S.val →
      ∃ j : Fin m, m - ℓ - 1 ≤ j.1 ∧ S.val = insert j S₀ ∧
        e.exteriorPower (m - ℓ) S =
          LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
            (wedgeVec (exteriorPower.ιMulti F (m - ℓ - 1) v) (e j)) := by
    intro S hsub
    have hcard_diff : (S.val \ S₀).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, Set.powersetCard.mem_iff.mp S.2, hS₀_card]; omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard_diff
    have hj_mem : j ∈ S.val \ S₀ := by rw [hj]; exact Finset.mem_singleton_self j
    rcases Finset.mem_sdiff.mp hj_mem with ⟨hjS, hjS₀⟩
    have hj_ge : m - ℓ - 1 ≤ j.1 := by
      by_contra hlt; push Not at hlt
      exact hjS₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hS_eq : S.val = insert j S₀ := by
      rw [← Finset.sdiff_union_of_subset hsub, hj, Finset.singleton_union]
    refine ⟨j, hj_ge, hS_eq, ?_⟩
    have hdeg_succ : m - ℓ - 1 + 1 = m - ℓ := by omega
    let u0 : Fin (m - ℓ - 1) → Fin m := fun r ↦ ⟨r.1, by omega⟩
    let u : Fin (m - ℓ - 1 + 1) → Fin m := Fin.snoc u0 j
    have hu_strict : StrictMono u := by
      intro a b hab
      induction b using Fin.lastCases with
      | last =>
        induction a using Fin.lastCases with
        | last => exact (lt_irrefl _ hab).elim
        | cast a' =>
          simp only [u, Fin.snoc_castSucc, Fin.snoc_last]
          exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le a'.2 hj_ge)
      | cast b' =>
        induction a using Fin.lastCases with
        | last => exact (not_lt_of_ge (Fin.le_last _) hab).elim
        | cast a' =>
          simp only [u, Fin.snoc_castSucc]
          exact Fin.mk_lt_mk.mpr (Fin.castSucc_lt_castSucc_iff.mp hab)
    let uEmb : Fin (m - ℓ) ↪o Fin m :=
      ⟨⟨u ∘ Fin.cast hdeg_succ.symm, hu_strict.injective.comp (Fin.cast_injective _)⟩,
        by intro a b; exact hu_strict.le_iff_le⟩
    have hrange_u : Set.range uEmb = (S.val : Set (Fin m)) := by
      rw [hS_eq]; ext x
      simp only [Set.mem_range, Finset.coe_insert, Set.mem_insert_iff, SetLike.mem_coe, S₀,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        change u (Fin.cast hdeg_succ.symm a) = j ∨ (u (Fin.cast hdeg_succ.symm a)).1 < m - ℓ - 1
        generalize Fin.cast hdeg_succ.symm a = p
        exact p.lastCases (Or.inl (by simp [u])) (fun r ↦ Or.inr (by simp [u, u0, r.2]))
      · rintro (rfl | hx)
        · refine ⟨(Fin.last _).cast hdeg_succ, ?_⟩
          change u (Fin.cast hdeg_succ.symm ((Fin.last _).cast hdeg_succ)) = x
          simp [u]
        · refine ⟨(⟨x.1, hx⟩ : Fin (m - ℓ - 1)).castSucc.cast hdeg_succ, ?_⟩
          change u (Fin.cast hdeg_succ.symm
            ((⟨x.1, hx⟩ : Fin (m - ℓ - 1)).castSucc.cast hdeg_succ)) = x
          have hcast :
              Fin.cast hdeg_succ.symm ((⟨x.1, hx⟩ : Fin (m - ℓ - 1)).castSucc.cast hdeg_succ) =
                (⟨x.1, hx⟩ : Fin (m - ℓ - 1)).castSucc := Fin.ext rfl
          rw [hcast]
          dsimp only [u]
          rw [Fin.snoc_castSucc]
    have hord : Set.powersetCard.ofFinEmbEquiv.symm S = uEmb := by
      refine OrderEmbedding.eq_of_range_eq ?_
      rw [hrange_u]; ext x
      exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S x
    have hvec : e ∘ uEmb =
        ((Fin.snoc v (e j) : Fin (m - ℓ - 1 + 1) → V) ∘ Fin.cast hdeg_succ.symm) := by
      ext a
      change e (u (Fin.cast hdeg_succ.symm a)) =
        (Fin.snoc v (e j) : Fin (m - ℓ - 1 + 1) → V) (Fin.cast hdeg_succ.symm a)
      generalize Fin.cast hdeg_succ.symm a = p
      exact p.lastCases (by simp [u]) (fun r ↦ by simp [u, u0, ← he_left r])
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, hord, hvec,
      ← exteriorPower.ofEq_ιMulti hdeg_succ (Fin.snoc v (e j)), ← wedgeVec_ιMulti]
  let y : V := ∑ S : Set.powersetCard (Fin m) (m - ℓ),
    if hS : S₀ ⊆ S.val then
      (e.exteriorPower (m - ℓ)).repr h S • e (Classical.choose (hS_elem S hS))
    else 0
  refine ⟨y, ?_⟩
  rw [← (e.exteriorPower (m - ℓ)).sum_repr h]
  dsimp [y]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs with hS
  · rw [map_smul]
    exact congrArg ((e.exteriorPower (m - ℓ)).repr h S • ·)
      (Classical.choose_spec (hS_elem S hS)).2.2
  · rw [hrepr_zero S hS, zero_smul, map_zero, map_zero]

end FlagAndKernelSecondMin

section SymplecticDimFour

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma det_append_pair_zero_one (e : Module.Basis (Fin 4) F V) (x y : V) :
    e.det (Fin.append ![e 0, e 1] ![x, y]) =
      e.repr x 2 * e.repr y 3 - e.repr x 3 * e.repr y 2 := by
  rw [Module.Basis.det_apply, Matrix.det_succ_column_zero, Fin.sum_univ_four]
  have hcol0 : ∀ i : Fin 4,
      e.toMatrix (Fin.append ![e 0, e 1] ![x, y]) i 0 = if i = 0 then 1 else 0 := fun i ↦ by
    rw [Module.Basis.toMatrix_apply]
    change e.repr (e 0) i = _
    rw [e.repr_self, Finsupp.single_apply]
    by_cases hi : i = 0 <;> simp [hi, eq_comm]
  simp only [hcol0, Fin.val_zero, pow_zero, one_mul, ↓reduceIte, Fin.val_one, Fin.isValue,
    Fin.reduceEq, mul_zero, zero_mul, add_zero]
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ (2 : Fin 3)) = (3 : Fin 4) from rfl,
    show (Fin.succAbove (0 : Fin 4) 0) = 1 from rfl,
    show (Fin.succAbove (0 : Fin 4) 1) = 2 from rfl,
    show (Fin.succAbove (0 : Fin 4) 2) = 3 from rfl,
    Module.Basis.toMatrix_apply,
    show Fin.append ![e 0, e 1] ![x, y] 1 = e 1 from rfl,
    show Fin.append ![e 0, e 1] ![x, y] 2 = x from rfl,
    show Fin.append ![e 0, e 1] ![x, y] 3 = y from rfl,
    e.repr_self, Finsupp.single_apply]
  simp; ring

private lemma det_append_pair_two_three (e : Module.Basis (Fin 4) F V) (x y : V) :
    e.det (Fin.append ![e 2, e 3] ![x, y]) =
      e.repr x 0 * e.repr y 1 - e.repr x 1 * e.repr y 0 := by
  rw [Module.Basis.det_apply, Matrix.det_succ_column_zero, Fin.sum_univ_four]
  have hcol0 : ∀ i : Fin 4,
      e.toMatrix (Fin.append ![e 2, e 3] ![x, y]) i 0 = if i = 2 then 1 else 0 := fun i ↦ by
    rw [Module.Basis.toMatrix_apply]
    change e.repr (e 2) i = _
    rw [e.repr_self, Finsupp.single_apply]
    by_cases hi : i = 2 <;> simp [hi, eq_comm]
  simp only [hcol0, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
  have hpow : (-1 : F) ^ (2 : ℕ) * 1 = 1 := by norm_num
  rw [hpow, one_mul, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ (2 : Fin 3)) = (3 : Fin 4) from rfl,
    show (Fin.succAbove (2 : Fin 4) 0) = 0 from rfl,
    show (Fin.succAbove (2 : Fin 4) 1) = 1 from rfl,
    show (Fin.succAbove (2 : Fin 4) 2) = 3 from rfl,
    Module.Basis.toMatrix_apply,
    show Fin.append ![e 2, e 3] ![x, y] 1 = e 3 from rfl,
    show Fin.append ![e 2, e 3] ![x, y] 2 = x from rfl,
    show Fin.append ![e 2, e 3] ![x, y] 3 = y from rfl,
    e.repr_self, Finsupp.single_apply]
  simp; ring

private lemma linearIndependent_pair_of_notMem_span_singleton {u w : V} (hu : u ≠ 0)
    (hw : w ∉ Submodule.span F {u}) : LinearIndependent F ![u, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have h01 : (![u, w] 0 = u ∧ ![u, w] 1 = w) := ⟨rfl, rfl⟩
  rw [h01.1, h01.2] at hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    apply hw
    have hw_eq : w = (-(g 1)⁻¹ * g 0) • u := by
      have h := eq_neg_of_add_eq_zero_right hg
      have h' : g 1 • w = (-g 0) • u := by simpa [neg_smul] using h
      calc w = (g 1)⁻¹ • (g 1 • w) := (inv_smul_smul₀ h1 w).symm
        _ = (g 1)⁻¹ • ((-g 0) • u) := by rw [h']
        _ = (-(g 1)⁻¹ * g 0) • u := by rw [smul_smul]; ring_nf
    rw [hw_eq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  rw [hg1, zero_smul, add_zero, smul_eq_zero] at hg
  have hg0 : g 0 = 0 := hg.resolve_right hu
  fin_cases i <;> assumption

private lemma qBinom_four_one_nat (q : ℕ) : qBinom q 4 1 = (q + 1) * (q ^ 2 + 1) := by
  rw [qBinom_one_right]; simp [Finset.sum_range_succ]; ring

private lemma qBinom_three_one_nat (q : ℕ) : qBinom q 3 1 = q ^ 2 + q + 1 := by
  rw [qBinom_one_right]; simp [Finset.sum_range_succ]; ring

private lemma qBinom_two_one_nat (q : ℕ) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_one_right]; simp [Finset.sum_range_succ]; ring

private lemma card_grassmannian_two_le [Fintype F] [FiniteDimensional F V]
    (P : Grassmannian F 1 V) (H : Submodule F V) (hPH : P.submodule ≤ H) :
    Nat.card {L : Grassmannian F 2 V // P.submodule ≤ L.submodule ∧ L.submodule ≤ H} =
      qBinom (Fintype.card F) (Module.finrank F H - 1) 1 := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  have hbij :
      (Finset.univ.filter (fun L : Grassmannian F 2 V ↦
        P.submodule ≤ L.submodule ∧ L.submodule ≤ H)).card =
        (Finset.univ.filter (fun U : Submodule F V ↦
          P.submodule ≤ U ∧ U ≤ H ∧
            Module.finrank F U = Module.finrank F P.submodule + 1)).card := by
    refine Finset.card_bij' (fun L _ ↦ L.submodule)
      (fun U hU ↦ ⟨U, inferInstance, by
        rw [P.finrank_submodule] at hU; exact (Finset.mem_filter.mp hU).2.2.2⟩)
      (fun L hL ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hL).2.1, (Finset.mem_filter.mp hL).2.2,
        by rw [L.finrank_submodule, P.finrank_submodule]⟩)
      (fun U hU ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hU).2.1, (Finset.mem_filter.mp hU).2.2.1⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hbij,
    Submodule.card_le_and_le_and_finrank_eq hPH 1, P.finrank_submodule]

/-- In $C(2, 4)$, any bivector $\xi \in \bigwedge^2 V$ of rank $4$ gives a codeword $c_\xi$ of
weight $q^2(q^2 + 1)$. -/
theorem hammingNorm_grassmannEval_bivectorRank_four_dim_four [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] (b : Module.Basis (Fin 4) F V) {ξ : ⋀[F]^2 V}
    (hξ : bivectorRank ξ = 4) :
    hammingNorm (grassmannEval b (by decide : 2 ≤ 4) ξ) =
      Fintype.card F ^ 2 * (Fintype.card F ^ 2 + 1) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  set q := Fintype.card F
  have hdimV : Module.finrank F V = 4 := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨v, hv, hξ_eq⟩ := (bivectorRank_eq_four_iff ξ).mp hξ
  have hspan : ⊤ ≤ Submodule.span F (Set.range v) := by
    rw [Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hv).trans (by rw [Fintype.card_fin, hdimV]))]
  let e : Module.Basis (Fin 4) F V := Module.Basis.mk hv hspan
  have he : ∀ i : Fin 4, e i = v i := Module.Basis.mk_apply hv hspan
  have hξ_e : ξ = exteriorPower.ιMulti F 2 ![e 0, e 1] + exteriorPower.ιMulti F 2 ![e 2, e 3] := by
    rw [hξ_eq, he 0, he 1, he 2, he 3]
  let symp : V →ₗ[F] V →ₗ[F] F :=
    { toFun := fun x ↦
        (e.repr x 0 • e.coord 1 - e.repr x 1 • e.coord 0) +
          (e.repr x 2 • e.coord 3 - e.repr x 3 • e.coord 2)
      map_add' := fun x y ↦ by
        ext z; simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          map_add, Finsupp.add_apply, smul_eq_mul]; ring
      map_smul' := fun c x ↦ by
        ext z; simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hsymp_apply : ∀ x y : V,
      symp x y = (e.repr x 0 * e.repr y 1 - e.repr x 1 * e.repr y 0) +
        (e.repr x 2 * e.repr y 3 - e.repr x 3 * e.repr y 2) := fun x y ↦ by
    simp [symp, e.coord_apply, smul_eq_mul]
  have hsymp_self : ∀ u : V, symp u u = 0 := fun u ↦ by rw [hsymp_apply]; ring
  have hsymp_ne : ∀ u : V, u ≠ 0 → symp u ≠ 0 := fun u hu h0 ↦ by
    apply hu; rw [← e.sum_repr u]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : e.repr u i = 0 := by
      have h1 := congrFun (congrArg DFunLike.coe h0)
      fin_cases i
      · have := h1 (e 1); simpa [hsymp_apply, e.repr_self] using this
      · have := h1 (e 0); simpa [hsymp_apply, e.repr_self] using this
      · have := h1 (e 3); simpa [hsymp_apply, e.repr_self] using this
      · have := h1 (e 2); simpa [hsymp_apply, e.repr_self] using this
    rw [hi, zero_smul]
  have heval_iff : ∀ (L : Grassmannian F 2 V) {u w : V} (hu : u ∈ L.submodule)
      (hw : w ∈ L.submodule) (hli : LinearIndependent F ![u, w]),
      grassmannEval b (by decide : 2 ≤ 4) ξ L ≠ 0 ↔ symp u w ≠ 0 := by
    intro L u w hu hw hli
    obtain ⟨c, hc_eq, hc_ne⟩ := exists_smul_pluckerRep_of_mem L (u := ![u, w])
      (fun i ↦ by fin_cases i <;> assumption)
    have hc0 : c ≠ 0 := hc_ne hli
    rw [grassmannEval_apply, ne_eq, evalOnBasis_eq_zero_iff,
      ← e.exteriorPowerTopEquiv.map_eq_zero_iff]
    have hc_mul : e.exteriorPowerTopEquiv (exteriorPower.wedge F V 2 2 ξ (pluckerRep L)) = 0 ↔
        c * e.exteriorPowerTopEquiv (exteriorPower.wedge F V 2 2 ξ (pluckerRep L)) = 0 := by
      simp [hc0]
    rw [hc_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← hc_eq, hξ_e, map_add, LinearMap.add_apply,
      map_add, exteriorPower.wedge_ιMulti, exteriorPower.wedge_ιMulti,
      e.exteriorPowerTopEquiv_apply_ιMulti, e.exteriorPowerTopEquiv_apply_ιMulti,
      det_append_pair_zero_one, det_append_pair_two_three, add_comm, ← hsymp_apply]
  let supp := Finset.univ.filter (fun L : Grassmannian F 2 V ↦
    grassmannEval b (by decide : 2 ≤ 4) ξ L ≠ 0)
  have hnorm : hammingNorm (grassmannEval b (by decide : 2 ≤ 4) ξ) = supp.card := by
    rw [hammingNorm, Finset.filter_congr_decidable]
  have hsum_swap :
      (∑ P : Grassmannian F 1 V, ∑ L ∈ supp, if P.submodule ≤ L.submodule then 1 else 0) =
        ∑ L ∈ supp, ∑ P : Grassmannian F 1 V, if P.submodule ≤ L.submodule then 1 else 0 :=
    Finset.sum_comm
  have hleft :
      (∑ L ∈ supp, ∑ P : Grassmannian F 1 V, if P.submodule ≤ L.submodule then 1 else 0) =
        supp.card * (q + 1) := by
    have hinner : ∀ L ∈ supp,
        (∑ P : Grassmannian F 1 V, if P.submodule ≤ L.submodule then 1 else 0) = q + 1 := by
      intro L _
      rw [← Finset.card_filter]
      have hbij :
          (Finset.univ.filter (fun P : Grassmannian F 1 V ↦ P.submodule ≤ L.submodule)).card =
            (Finset.univ.filter (fun U : Submodule F V ↦
              U ≤ L.submodule ∧ Module.finrank F U = 1)).card := by
        refine Finset.card_bij' (fun P _ ↦ P.submodule)
          (fun U hU ↦ ⟨U, inferInstance, (Finset.mem_filter.mp hU).2.2⟩)
          (fun P hP ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hP).2, P.finrank_submodule⟩)
          (fun U hU ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hU).2.1⟩)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      rw [hbij, Submodule.card_le_and_finrank_eq L.submodule 1, L.finrank_submodule,
        qBinom_two_one_nat]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hright :
      (∑ P : Grassmannian F 1 V, ∑ L ∈ supp, if P.submodule ≤ L.submodule then 1 else 0) =
        (q ^ 2 * (q ^ 2 + 1)) * (q + 1) := by
    have hinner : ∀ P : Grassmannian F 1 V,
        (∑ L ∈ supp, if P.submodule ≤ L.submodule then 1 else 0) = q ^ 2 := by
      intro P
      have hP_pos : (0 : ℕ) < Module.finrank F P.submodule := by rw [P.finrank_submodule]; decide
      obtain ⟨u, huP, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (mt Submodule.finrank_eq_zero.mpr hP_pos.ne')
      have hP_span : P.submodule = Submodule.span F {u} := by
        refine (Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huP)) ?_).symm
        rw [finrank_span_singleton hu_ne, P.finrank_submodule]
      set H := LinearMap.ker (symp u)
      have hPH : P.submodule ≤ H := by
        rw [hP_span, Submodule.span_le]
        rintro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hsymp_self u
      have hdimH : Module.finrank F H = 3 := by
        have hrange : LinearMap.range (symp u) = ⊤ := by
          refine Submodule.eq_top_of_finrank_eq ?_
          have hpos : 0 < Module.finrank F (LinearMap.range (symp u)) :=
            Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp (by
              rw [LinearMap.range_eq_bot]; exact hsymp_ne u hu_ne))
          have hle : Module.finrank F (LinearMap.range (symp u)) ≤ 1 :=
            (Submodule.finrank_le _).trans (by rw [Module.finrank_self])
          rw [Module.finrank_self]; omega
        have hrn := LinearMap.finrank_range_add_finrank_ker (symp u)
        rw [hrange, finrank_top, Module.finrank_self, hdimV] at hrn
        dsimp only [H]; omega
      have hL_iff : ∀ L : Grassmannian F 2 V, P.submodule ≤ L.submodule →
          (L ∈ supp ↔ ¬ L.submodule ≤ H) := fun L hPL ↦ by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hL hLH ↦ ?_, fun hnot ↦ ?_⟩
        · have hnotP : ¬ L.submodule ≤ P.submodule := fun hLP ↦ by
            have := Submodule.finrank_mono hLP
            rw [L.finrank_submodule, P.finrank_submodule] at this; omega
          obtain ⟨w, hwL, hwP⟩ := IsConcreteLE.not_le_iff_exists.mp hnotP
          have hli := linearIndependent_pair_of_notMem_span_singleton hu_ne (hP_span ▸ hwP)
          exact (heval_iff L (hPL huP) hwL hli).mp hL (hLH hwL)
        · obtain ⟨w, hwL, hwH⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
          have hwP : w ∉ P.submodule := fun hmem ↦ hwH (hPH hmem)
          have hli := linearIndependent_pair_of_notMem_span_singleton hu_ne (hP_span ▸ hwP)
          exact (heval_iff L (hPL huP) hwL hli).mpr hwH
      have hcard_eq :
          (∑ L ∈ supp, if P.submodule ≤ L.submodule then 1 else 0) =
            (Finset.univ.filter (fun L : Grassmannian F 2 V ↦
              P.submodule ≤ L.submodule ∧ ¬ L.submodule ≤ H)).card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext L
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hL, hPL⟩ ↦ ⟨hPL, (hL_iff L hPL).mp hL⟩,
          fun ⟨hPL, hnot⟩ ↦ ⟨(hL_iff L hPL).mpr hnot, hPL⟩⟩
      rw [hcard_eq]
      have hsplit := Finset.card_filter_add_card_filter_not (fun L : Grassmannian F 2 V ↦
        L.submodule ≤ H) (s := Finset.univ.filter (fun L : Grassmannian F 2 V ↦
          P.submodule ≤ L.submodule))
      rw [Finset.filter_filter, Finset.filter_filter] at hsplit
      have htot :
          (Finset.univ.filter (fun L : Grassmannian F 2 V ↦ P.submodule ≤ L.submodule)).card =
            q ^ 2 + q + 1 := by
        have h1 := card_grassmannian_two_le P ⊤ le_top
        simp only [finrank_top, hdimV, Nat.reduceSub, qBinom_three_one_nat,
          Nat.card_eq_fintype_card] at h1
        rw [← h1, ← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun ⟨L, hL⟩ ↦ ⟨L, (Finset.mem_filter.mp hL).2, le_top⟩,
           fun ⟨L, hL⟩ ↦ ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL.1⟩⟩,
           fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      have hsub :
          (Finset.univ.filter (fun L : Grassmannian F 2 V ↦
            P.submodule ≤ L.submodule ∧ L.submodule ≤ H)).card = q + 1 := by
        have h1 := card_grassmannian_two_le P H hPH
        rw [hdimH, show 3 - 1 = 2 from rfl, qBinom_two_one_nat, Nat.card_eq_fintype_card] at h1
        rw [← h1, ← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun ⟨L, hL⟩ ↦ ⟨L, (Finset.mem_filter.mp hL).2⟩,
           fun ⟨L, hL⟩ ↦ ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩,
           fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      rw [htot, hsub] at hsplit
      omega
    have hcardP : Fintype.card (Grassmannian F 1 V) = (q + 1) * (q ^ 2 + 1) := by
      rw [← Nat.card_eq_fintype_card, natCard_grassmannian hdimV, qBinom_four_one_nat]
    rw [Finset.sum_congr rfl fun P _ ↦ hinner P, Finset.sum_const, Finset.card_univ, hcardP,
      smul_eq_mul]
    ring
  rw [hleft, hright] at hsum_swap
  rw [hnorm]
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q + 1) hsum_swap.symm

/-- Converse in $C(2, 4)$: any bivector $\xi \in \bigwedge^2 V$ whose codeword has weight
$q^2(q^2 + 1)$ must have `bivectorRank ξ = 4`. -/
theorem bivectorRank_eq_four_of_second_min_dim_four [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] (b : Module.Basis (Fin 4) F V) {ξ : ⋀[F]^2 V}
    (hwt : hammingNorm (grassmannEval b (by decide : 2 ≤ 4) ξ) =
      Fintype.card F ^ 2 * (Fintype.card F ^ 2 + 1)) :
    bivectorRank ξ = 4 := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hdimV : Module.finrank F V = 4 := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨r, hr⟩ := even_bivectorRank ξ
  have hle : bivectorRank ξ ≤ 4 := by
    rw [bivectorRank_def, ← hdimV]; exact Submodule.finrank_le _
  have hne0 : bivectorRank ξ ≠ 0 := by
    intro h0; rw [(bivectorRank_eq_zero_iff ξ).mp h0, map_zero, hammingNorm_zero] at hwt
    have hpos : 0 < q ^ 2 * (q ^ 2 + 1) := Nat.mul_pos (pow_pos (by omega) 2) (by omega)
    omega
  have hne2 : bivectorRank ξ ≠ 2 := by
    intro h2
    have hmin := hammingNorm_grassmannEval_of_isDecomposable b (by decide : 2 ≤ 4)
      ((bivectorRank_eq_two_iff_isDecomposable ξ).mp h2)
    rw [hmin, show q ^ (2 * (4 - 2)) = q ^ 2 * q ^ 2 by ring] at hwt
    have h1 : q ^ 2 * (q ^ 2 + 1) = q ^ 2 * q ^ 2 + q ^ 2 * 1 := by ring
    have hpos : 0 < q ^ 2 * 1 := by positivity
    omega
  omega

end SymplecticDimFour

section DattaDuttaThm410

universe u v

private lemma grassmannEval_min_weight {F : Type u} {V : Type v} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓm : ℓ ≤ m) (b : Module.Basis (Fin m) F V) {f : ⋀[F]^(m - ℓ) V}
    (hf : f ≠ 0) :
    Fintype.card F ^ (ℓ * (m - ℓ)) ≤ hammingNorm (grassmannEval b hℓm f) := by
  classical
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let A := basisPartialFlag b (DimensionSeq.top ℓ m hℓm)
  have hschub_univ : schubertVariety A = Set.univ := schubertVariety_top hℓm hdimV A
  have hne : schubertEval A b hℓm f ≠ 0 := fun h0 ↦ by
    apply hf
    apply grassmannEval_injective b hℓm
    ext L
    have hmem : L ∈ schubertVariety A := hschub_univ ▸ Set.mem_univ L
    simpa [grassmannEval_apply, schubertEval_apply] using congrFun h0 ⟨L, hmem⟩
  have hmin := minimumDistance_schubertCode A b hℓm
    (by rw [schubertCode_def]; exact LinearMap.mem_range_self _ f) hne
  rw [DimensionSeq.delta_top] at hmin
  have hnorm_eq : hammingNorm (schubertEval A b hℓm f) =
      hammingNorm (grassmannEval b hℓm f) := by
    rw [hammingNorm, hammingNorm, Finset.filter_congr_decidable]
    refine Finset.card_bij' (fun L _ ↦ L.1) (fun L _ ↦ ⟨L, hschub_univ ▸ Set.mem_univ L⟩)
      (fun L hL ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [schubertEval_apply, grassmannEval_apply] using (Finset.mem_filter.mp hL).2⟩)
      (fun L hL ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [schubertEval_apply, grassmannEval_apply] using (Finset.mem_filter.mp hL).2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact hnorm_eq ▸ hmin

private lemma sum_hyperplanes_card_grassmannSupport_eq {F : Type u} {V : Type v} [Field F]
    [Fintype F] [DecidableEq F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ < m) (b : Module.Basis (Fin m) F V)
    (f : ⋀[F]^(m - ℓ) V) :
    (∑ W ∈ Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = m - 1),
      (Finset.univ.filter (fun L : Grassmannian F ℓ W ↦
        evalOnBasis b (Nat.le_of_lt hℓm) f
          (pluckerRep (L.map W.subtype W.injective_subtype)) ≠ 0)).card) =
      qBinom (Fintype.card F) (m - ℓ) 1 * hammingNorm (grassmannEval b (Nat.le_of_lt hℓm) f) := by
  classical
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let Wset := Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = m - 1)
  let supp := Finset.univ.filter (fun L : Grassmannian F ℓ V ↦
    grassmannEval b (Nat.le_of_lt hℓm) f L ≠ 0)
  have hstep1 :
      (∑ W ∈ Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = m - 1),
        (Finset.univ.filter (fun L : Grassmannian F ℓ W ↦
          evalOnBasis b (Nat.le_of_lt hℓm) f
            (pluckerRep (L.map W.subtype W.injective_subtype)) ≠ 0)).card) =
        ∑ W ∈ Wset, ∑ L ∈ supp, if L.submodule ≤ W then 1 else 0 := by
    rw [Finset.filter_congr_decidable]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    have hbij :
        (Finset.univ.filter (fun L : Grassmannian F ℓ W ↦
          evalOnBasis b (Nat.le_of_lt hℓm) f
            (pluckerRep (L.map W.subtype W.injective_subtype)) ≠ 0)).card =
          (supp.filter (fun L : Grassmannian F ℓ V ↦ L.submodule ≤ W)).card := by
      refine Finset.card_bij' (fun L _ ↦ L.map W.subtype W.injective_subtype)
        (fun L hL ↦ ⟨L.submodule.comap W.subtype, inferInstance, by
          have h1 := (Submodule.equivMapOfInjective W.subtype W.injective_subtype
            (L.submodule.comap W.subtype)).finrank_eq
          rw [Submodule.map_comap_subtype,
            inf_of_le_right (Finset.mem_filter.mp hL).2, L.finrank_submodule] at h1
          exact h1⟩)
        (fun L hL ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [grassmannEval_apply]; exact (Finset.mem_filter.mp hL).2⟩,
            by rw [Grassmannian.map_submodule]; exact Submodule.map_subtype_le W L.submodule⟩)
        (fun L hL ↦ by
          have hL' := Finset.mem_filter.mp hL
          let L_W : Grassmannian F ℓ W := ⟨L.submodule.comap W.subtype, inferInstance, by
            have h1 := (Submodule.equivMapOfInjective W.subtype W.injective_subtype
              (L.submodule.comap W.subtype)).finrank_eq
            rw [Submodule.map_comap_subtype, inf_of_le_right hL'.2, L.finrank_submodule] at h1
            exact h1⟩
          have hmap : L_W.map W.subtype W.injective_subtype = L := Grassmannian.ext <| by
            change (L.submodule.comap W.subtype).map W.subtype = L.submodule
            rw [Submodule.map_comap_subtype, inf_of_le_right hL'.2]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hmap, ← grassmannEval_apply]
          exact (Finset.mem_filter.mp hL'.1).2)
        (fun L _ ↦ Grassmannian.ext <| by
          change (L.map W.subtype W.injective_subtype).submodule.comap W.subtype = L.submodule
          rw [Grassmannian.map_submodule, Submodule.comap_map_eq_of_injective W.injective_subtype])
        (fun L hL ↦ Grassmannian.ext <| by
          change (L.submodule.comap W.subtype).map W.subtype = L.submodule
          rw [Submodule.map_comap_subtype, inf_of_le_right (Finset.mem_filter.mp hL).2])
    rw [hbij, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hstep1, Finset.sum_comm]
  have hinner : ∀ L ∈ supp,
      (∑ W ∈ Wset, if L.submodule ≤ W then 1 else 0) = qBinom (Fintype.card F) (m - ℓ) 1 := by
    intro L _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have heq : Wset.filter (fun W : Submodule F V ↦ L.submodule ≤ W) =
        Finset.univ.filter (fun W : Submodule F V ↦
          L.submodule ≤ W ∧ W ≤ ⊤ ∧
            Module.finrank F W = Module.finrank F L.submodule + (m - 1 - ℓ)) := by
      ext W
      simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and, le_top,
        L.finrank_submodule]
      constructor
      · rintro ⟨hdimW, hLW⟩; exact ⟨hLW, by omega⟩
      · rintro ⟨hLW, hdimW⟩; exact ⟨by omega, hLW⟩
    rw [heq, Submodule.card_le_and_le_and_finrank_eq (le_top : L.submodule ≤ ⊤) (m - 1 - ℓ),
      finrank_top, hdimV, L.finrank_submodule, show m - 1 - ℓ = m - ℓ - 1 from by omega,
      qBinom_symm (Fintype.card F) (by omega : 1 ≤ m - ℓ)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm, hammingNorm,
    Finset.filter_congr_decidable]

private lemma qBinom_one_right_mul_add_lt {q ℓ : ℕ} (hq : 2 ≤ q) (hℓ : 3 ≤ ℓ) :
    qBinom q 2 1 * (q ^ ℓ + q ^ (ℓ - 2)) < qBinom q (ℓ + 2) 1 := by
  have hmul : (qBinom q 2 1 * (q ^ ℓ + q ^ (ℓ - 2))) * (q - 1) < qBinom q (ℓ + 2) 1 * (q - 1) := by
    have hcalc : qBinom q 2 1 * (q ^ ℓ + q ^ (ℓ - 2)) * (q - 1) =
        (qBinom q 2 1 * (q - 1)) * (q ^ ℓ + q ^ (ℓ - 2)) := by ring
    rw [hcalc, qBinom_one_right_mul_sub_one q 2, qBinom_one_right_mul_sub_one q (ℓ + 2)]
    have hpow2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
    have hpowl : 1 ≤ q ^ (ℓ + 2) := Nat.one_le_pow (ℓ + 2) q (by omega)
    have hpowm2 : 2 ≤ q ^ (ℓ - 2) := le_trans hq (Nat.le_self_pow (by omega) q)
    zify [hpow2, hpowl]
    have hp1 : (q : ℤ) ^ 2 * (q : ℤ) ^ ℓ = (q : ℤ) ^ (ℓ + 2) := by rw [← pow_add]; ring_nf
    have hp2 : (q : ℤ) ^ 2 * (q : ℤ) ^ (ℓ - 2) = (q : ℤ) ^ ℓ := by rw [← pow_add]; congr 1; omega
    have hexp : ((q : ℤ) ^ 2 - 1) * ((q : ℤ) ^ ℓ + (q : ℤ) ^ (ℓ - 2)) =
        (q : ℤ) ^ (ℓ + 2) - (q : ℤ) ^ (ℓ - 2) := by linear_combination hp1 + hp2
    rw [hexp]; linarith [show (2 : ℤ) ≤ (q : ℤ) ^ (ℓ - 2) from by exact_mod_cast hpowm2]
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma qBinom_one_right_mul_pow_lt {q ℓ m : ℕ} (hq : 2 ≤ q) (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) :
    qBinom q (m - ℓ) 1 * q ^ ℓ < qBinom q m 1 := by
  have hmul : (qBinom q (m - ℓ) 1 * q ^ ℓ) * (q - 1) < qBinom q m 1 * (q - 1) := by
    have hcalc : (qBinom q (m - ℓ) 1 * q ^ ℓ) * (q - 1) =
        (qBinom q (m - ℓ) 1 * (q - 1)) * q ^ ℓ := by ring
    rw [hcalc, qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one]
    have h1 : 1 ≤ q ^ (m - ℓ) := Nat.one_le_pow _ q (by omega)
    have h2 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    have h3 : 4 ≤ q ^ ℓ := le_trans (by norm_num) (le_trans (Nat.pow_le_pow_left hq 2)
      (Nat.pow_le_pow_right (by omega) hℓ))
    zify [h1, h2]
    have hexp : (q : ℤ) ^ (m - ℓ) * (q : ℤ) ^ ℓ = (q : ℤ) ^ m := by rw [← pow_add]; congr 1; omega
    have hlin : ((q : ℤ) ^ (m - ℓ) - 1) * (q : ℤ) ^ ℓ = (q : ℤ) ^ m - (q : ℤ) ^ ℓ := by
      linear_combination hexp
    rw [hlin]; linarith [show (4 : ℤ) ≤ (q : ℤ) ^ ℓ from by exact_mod_cast h3]
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma hyperplane_f1_ne_zero {F : Type u} {V : Type v} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {ℓ m : ℕ} (hℓm : ℓ < m)
    (b : Module.Basis (Fin m) F V) (W : Submodule F V) (bW : Module.Basis (Fin (m - 1)) F W)
    {e_m : V} (he_m : e_m ∉ W) (f₁ : ⋀[F]^(m - ℓ - 1) W) (f₂ : ⋀[F]^(m - ℓ) W)
    {f : ⋀[F]^(m - ℓ) V}
    (hf_eq : f =
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
        (TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - ℓ - 1)
          (exteriorPower.map (m - ℓ - 1) W.subtype f₁)) +
      exteriorPower.map (m - ℓ) W.subtype f₂)
    (hno : ∃ L : Grassmannian F ℓ W,
      evalOnBasis b (Nat.le_of_lt hℓm) f
        (pluckerRep (L.map W.subtype W.injective_subtype)) ≠ 0) :
    LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) (by omega : m - ℓ - 1 = (m - 1) - ℓ)) f₁ ≠ 0 := by
  intro h0; obtain ⟨L, hL⟩ := hno; apply hL
  refine (evalOnBasis_hyperplane_decomp_map_eq_zero_iff hℓm b W bW he_m f₁ f₂ hf_eq L).mpr ?_
  rw [h0, map_zero, LinearMap.zero_apply]

private lemma second_min_lt_of_m_eq_add_two {F : Type u} {V : Type v} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (b : Module.Basis (Fin (ℓ + 2)) F V) {f : ⋀[F]^(ℓ + 2 - ℓ) V}
    (hno : ∀ W : Submodule F V, Module.finrank F W = ℓ + 2 - 1 →
      ∃ L : Grassmannian F ℓ W,
        evalOnBasis b (by omega) f (pluckerRep (L.map W.subtype W.injective_subtype)) ≠ 0) :
    Fintype.card F ^ (ℓ * (ℓ + 2 - ℓ) - 2) * (Fintype.card F ^ 2 + 1) <
      hammingNorm (grassmannEval b (by omega : ℓ ≤ ℓ + 2) f) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hdimV : Module.finrank F V = ℓ + 2 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hW_eq : ∀ W : Submodule F V, Module.finrank F W = ℓ + 2 - 1 →
      (Finset.univ.filter (fun L : Grassmannian F ℓ W ↦
        evalOnBasis b (by omega) f (pluckerRep (L.map W.subtype W.injective_subtype)) ≠ 0)).card =
        q ^ ℓ := by
    intro W hdimW
    obtain ⟨bW, e_m, f₁, f₂, he_m, hf_eq, hwt_f₁⟩ :=
      exists_hyperplane_eval_decomp (by omega) b W hdimW f
    have hne_f₁' := hyperplane_f1_ne_zero (by omega) b W bW he_m f₁ f₂ hf_eq (hno W hdimW)
    let f₁' := LinearEquiv.ofEq _ _
      (congrArg (⋀[F]^· W) (by omega : ℓ + 2 - ℓ - 1 = (ℓ + 2 - 1) - ℓ)) f₁
    have hf₁'_1 : LinearEquiv.ofEq _ _
        (congrArg (⋀[F]^· W) (by omega : (ℓ + 2 - 1) - ℓ = 1)) f₁' ≠ 0 := by
      intro h0; apply hne_f₁'; apply Subtype.coe_injective
      simpa [f₁', coe_linearEquiv_ofEq_exteriorPower] using
        congrArg (fun x : ⋀[F]^1 W ↦ (x : ExteriorAlgebra F W)) h0
    have hdec := (isDecomposable_ofEq_iff (by omega : (ℓ + 2 - 1) - ℓ = 1) f₁').mp
      (isDecomposable_of_degree_one hf₁'_1)
    have hcard :
        (Finset.univ.filter (fun L : Grassmannian F ℓ W ↦
          evalOnBasis b (by omega) f (pluckerRep (L.map W.subtype W.injective_subtype)) ≠ 0)).card =
          hammingNorm (grassmannEval bW (by omega : ℓ ≤ ℓ + 2 - 1) f₁') := by
      rw [Finset.filter_congr_decidable]; exact hwt_f₁.symm
    rw [hcard, hammingNorm_grassmannEval_of_isDecomposable bW (by omega) hdec,
      show ℓ + 2 - 1 - ℓ = 1 from by omega, mul_one]
  have hsum := sum_hyperplanes_card_grassmannSupport_eq (by omega : 1 ≤ ℓ)
    (by omega : ℓ < ℓ + 2) b f
  have h2 : ℓ + 2 - ℓ = 2 := by omega
  have hbinom2 : qBinom q (ℓ + 2 - ℓ) 1 = qBinom q 2 1 := by rw [h2]
  rw [hbinom2] at hsum
  let Wset := Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = ℓ + 2 - 1)
  have hWset_card : Wset.card = qBinom q (ℓ + 2) 1 := by
    rw [Submodule.card_finrank_eq (ℓ + 2 - 1), hdimV,
      show ℓ + 2 - 1 = (ℓ + 2) - 1 from rfl, qBinom_symm q (by omega : 1 ≤ ℓ + 2)]
  have hsum_val : qBinom q 2 1 * hammingNorm (grassmannEval b (by omega) f) =
      qBinom q (ℓ + 2) 1 * q ^ ℓ := by
    rw [← hsum, ← hWset_card, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun W hW ↦ hW_eq W (Finset.mem_filter.mp hW).2
  have hqlt := qBinom_one_right_mul_add_lt hq hℓ3
  have hstrict :
      qBinom q 2 1 * (q ^ (ℓ * (ℓ + 2 - ℓ) - 2) * (q ^ 2 + 1)) <
        qBinom q 2 1 * hammingNorm (grassmannEval b (by omega) f) := by
    have hmul_eq : q ^ (ℓ * (ℓ + 2 - ℓ) - 2) * (q ^ 2 + 1) = (q ^ ℓ + q ^ (ℓ - 2)) * q ^ ℓ := by
      rw [show ℓ * (ℓ + 2 - ℓ) - 2 = 2 * ℓ - 2 from by rw [h2, mul_comm]]
      calc q ^ (2 * ℓ - 2) * (q ^ 2 + 1)
          = q ^ (2 * ℓ - 2 + 2) + q ^ (2 * ℓ - 2) := by rw [mul_add, ← pow_add, mul_one]
        _ = q ^ (ℓ + ℓ) + q ^ (ℓ - 2 + ℓ) := by
            rw [show 2 * ℓ - 2 + 2 = ℓ + ℓ from by omega, show ℓ - 2 + ℓ = 2 * ℓ - 2 from by omega]
        _ = (q ^ ℓ + q ^ (ℓ - 2)) * q ^ ℓ := by rw [pow_add, pow_add]; ring
    rw [hmul_eq, ← mul_assoc, hsum_val]
    exact Nat.mul_lt_mul_of_pos_right hqlt (pow_pos (by omega) ℓ)
  exact Nat.lt_of_mul_lt_mul_left hstrict

private lemma second_min_lt_of_forall_hyperplane_ge {F : Type u} {V : Type v} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 3 ≤ m) (b : Module.Basis (Fin m) F V)
    {f : ⋀[F]^(m - ℓ) V}
    (hW_ge : ∀ W : Submodule F V, Module.finrank F W = m - 1 →
      Fintype.card F ^ (ℓ * (m - 1 - ℓ) - 2) * (Fintype.card F ^ 2 + 1) ≤
        (Finset.univ.filter (fun L : Grassmannian F ℓ W ↦
          evalOnBasis b (by omega) f
            (pluckerRep (L.map W.subtype W.injective_subtype)) ≠ 0)).card) :
    Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1) <
      hammingNorm (grassmannEval b (by omega : ℓ ≤ m) f) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hsum := sum_hyperplanes_card_grassmannSupport_eq (by omega : 1 ≤ ℓ) (by omega : ℓ < m) b f
  let Wset := Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = m - 1)
  have hWset_card : Wset.card = qBinom q m 1 := by
    rw [Submodule.card_finrank_eq (m - 1), hdimV, qBinom_symm q (by omega : 1 ≤ m)]
  have hlower :
      Wset.card * (q ^ (ℓ * (m - 1 - ℓ) - 2) * (q ^ 2 + 1)) ≤
        qBinom q (m - ℓ) 1 * hammingNorm (grassmannEval b (by omega) f) := by
    rw [← hsum, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun W hW ↦ by
      rw [Finset.filter_congr_decidable]; exact hW_ge W (Finset.mem_filter.mp hW).2
  rw [hWset_card] at hlower
  have hqlt := qBinom_one_right_mul_pow_lt hq hℓ (by omega : ℓ < m)
  have h2le : 2 ≤ ℓ * (m - 1 - ℓ) := by
    have := Nat.mul_le_mul hℓ (by omega : 2 ≤ m - 1 - ℓ); omega
  have hstrict :
      qBinom q (m - ℓ) 1 * (q ^ (ℓ * (m - ℓ) - 2) * (q ^ 2 + 1)) <
        qBinom q (m - ℓ) 1 * hammingNorm (grassmannEval b (by omega) f) := by
    have hmul_eq : qBinom q (m - ℓ) 1 * (q ^ (ℓ * (m - ℓ) - 2) * (q ^ 2 + 1)) =
        (qBinom q (m - ℓ) 1 * q ^ ℓ) * (q ^ (ℓ * (m - 1 - ℓ) - 2) * (q ^ 2 + 1)) := by
      have hexp : ℓ + (ℓ * (m - 1 - ℓ) - 2) = ℓ * (m - ℓ) - 2 := by
        have hmul1 : ℓ * (m - ℓ) = ℓ + ℓ * (m - 1 - ℓ) := by
          calc ℓ * (m - ℓ) = ℓ * (1 + (m - 1 - ℓ)) := by congr 1; omega
            _ = ℓ + ℓ * (m - 1 - ℓ) := by ring
        omega
      calc qBinom q (m - ℓ) 1 * (q ^ (ℓ * (m - ℓ) - 2) * (q ^ 2 + 1))
          = qBinom q (m - ℓ) 1 * ((q ^ ℓ * q ^ (ℓ * (m - 1 - ℓ) - 2)) * (q ^ 2 + 1)) := by
            rw [← pow_add, hexp]
        _ = _ := by ring
    rw [hmul_eq]
    exact lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hqlt (Nat.mul_pos (pow_pos (by omega) _) (by omega))) hlower
  exact Nat.lt_of_mul_lt_mul_left hstrict

private lemma weight_gap_of_exists_hyperplane_min {F : Type u} {V : Type v} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m) (b : Module.Basis (Fin m) F V)
    {f : ⋀[F]^(m - ℓ) V} (W : Submodule F V) (hdimW : Module.finrank F W = m - 1)
    (hW_min :
      (Finset.univ.filter (fun L : Grassmannian F ℓ W ↦
        evalOnBasis b (by omega) f (pluckerRep (L.map W.subtype W.injective_subtype)) ≠ 0)).card =
        Fintype.card F ^ (ℓ * (m - 1 - ℓ))) :
    hammingNorm (grassmannEval b (by omega : ℓ ≤ m) f) = Fintype.card F ^ (ℓ * (m - ℓ)) ∨
      Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1) ≤
        hammingNorm (grassmannEval b (by omega : ℓ ≤ m) f) := by
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨bW, e_m, f₁, f₂, he_m, hf_eq, hwt_f₁⟩ :=
    exists_hyperplane_eval_decomp (by omega) b W hdimW f
  have hW_min' : hammingNorm (grassmannEval bW (by omega : ℓ ≤ m - 1)
      (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) (by omega : m - ℓ - 1 = (m - 1) - ℓ)) f₁)) =
      Fintype.card F ^ (ℓ * (m - 1 - ℓ)) := by rw [hwt_f₁]; convert hW_min
  have hf₁ : IsDecomposable f₁ := (isDecomposable_ofEq_iff
    (by omega : m - ℓ - 1 = (m - 1) - ℓ) f₁).mp
    (isDecomposable_of_hammingNorm_grassmannEval_eq_min bW (by omega) hW_min')
  obtain ⟨A, hA0⟩ := exists_partialFlag_secondMinSeq_zero_eq (F := F) (V := V)
    hℓ hm hdimV ((annihilatorSubspace f₁).map W.subtype) (by
      rw [Submodule.finrank_map_subtype_eq, hf₁.finrank_annihilatorSubspace])
  have heq := hammingNorm_grassmannEval_eq_schubertEval_add_of_hyperplane_min
    hℓ hm b W hdimW he_m hf₁ f₂ hf_eq A hA0
  by_cases hsch : schubertEval A b (by omega) f = 0
  · left; rw [heq, hsch, hammingNorm_zero, zero_add]
  · right
    have hmin_sch := minimumDistance_schubertCode A b (by omega)
      (by rw [schubertCode_def]; exact LinearMap.mem_range_self _ f) hsch
    rw [DimensionSeq.delta_secondMinSeq] at hmin_sch
    have h2le : 2 ≤ ℓ * (m - ℓ) := by
      have := Nat.mul_le_mul hℓ (by omega : 2 ≤ m - ℓ); omega
    have hpow : Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1) =
        Fintype.card F ^ (ℓ * (m - ℓ) - 2) + Fintype.card F ^ (ℓ * (m - ℓ)) := by
      rw [mul_add, mul_one, ← pow_add, Nat.sub_add_cancel h2le, add_comm]
    rw [hpow, heq]
    exact Nat.add_le_add_right hmin_sch _

private lemma dattaDutta_weight_gap_aux {F : Type u} [Field F] [Fintype F] [DecidableEq F] :
    ∀ N : ℕ, ∀ {U : Type v} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
      {ℓ m : ℕ} (_hN : m + ℓ = N) (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m)
      (b : Module.Basis (Fin m) F U) {f : ⋀[F]^(m - ℓ) U} (hf : f ≠ 0),
      hammingNorm (grassmannEval b (by omega) f) = Fintype.card F ^ (ℓ * (m - ℓ)) ∨
        Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1) ≤
          hammingNorm (grassmannEval b (by omega) f) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro U _ _ _ ℓ m hN hℓ hm b f hf
    classical
    have : Finite U := Module.finite_of_finite F
    cases nonempty_fintype U
    set q := Fintype.card F
    have hdimU : Module.finrank F U = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    by_cases hcase1 : ∃ W : Submodule F U, Module.finrank F W = m - 1 ∧
        ∀ L : Grassmannian F ℓ W,
          evalOnBasis b (by omega) f (pluckerRep (L.map W.subtype W.injective_subtype)) = 0
    · obtain ⟨W, hdimW, hvan⟩ := hcase1
      obtain ⟨f₂, rfl⟩ := exists_map_of_forall_grassmannian_eval_eq_zero (by omega) (by omega)
        b W hdimW hvan
      have hf₂ : f₂ ≠ 0 := fun h0 ↦ hf (by simp [h0])
      let bW : Module.Basis (Fin (m - 1)) F W := Module.finBasisOfFinrankEq F W hdimW
      let f₂' : ⋀[F]^((m - 1) - (ℓ - 1)) W :=
        LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) (by omega : m - ℓ = (m - 1) - (ℓ - 1))) f₂
      have hf₂' : f₂' ≠ 0 := fun h0 ↦ hf₂ (Subtype.coe_injective <| by
        simpa [f₂', coe_linearEquiv_ofEq_exteriorPower] using
          congrArg (fun x : ⋀[F]^((m - 1) - (ℓ - 1)) W ↦ (x : ExteriorAlgebra F W)) h0)
      rw [hammingNorm_grassmannEval_hyperplane_lift (by omega) (by omega) b W bW f₂]
      change q ^ (m - ℓ) * hammingNorm (grassmannEval bW (by omega) f₂') = q ^ (ℓ * (m - ℓ)) ∨
        q ^ (ℓ * (m - ℓ) - 2) * (q ^ 2 + 1) ≤
          q ^ (m - ℓ) * hammingNorm (grassmannEval bW (by omega) f₂')
      have hmul_sum : ℓ * (m - ℓ) = (m - ℓ) + (ℓ - 1) * (m - ℓ) := by
        calc ℓ * (m - ℓ) = (1 + (ℓ - 1)) * (m - ℓ) := by rw [Nat.add_sub_of_le (by omega)]
          _ = (m - ℓ) + (ℓ - 1) * (m - ℓ) := by ring
      rcases eq_or_lt_of_le hℓ with rfl | hℓ3
      · have hdec : IsDecomposable f₂' :=
          isDecomposable_of_succ_eq_finrank
            (by rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]; omega) hf₂'
        rw [hammingNorm_grassmannEval_of_isDecomposable bW (by omega) hdec]
        left; rw [← pow_add]; congr 1
        rw [show m - 1 - 1 = m - 2 from by omega]; ring
      · have hih := @ih (m - 1 + (ℓ - 1)) (by omega) W _ _ _ (ℓ - 1) (m - 1) rfl
          (by omega) (by omega) bW f₂' hf₂'
        have h1 : m - 1 - (ℓ - 1) = m - ℓ := by omega
        rcases hih with hmin | hge
        · left; rw [hmin, ← pow_add, h1, hmul_sum]
        · right; rw [show (ℓ - 1) * (m - 1 - (ℓ - 1)) = (ℓ - 1) * (m - ℓ) by rw [h1]] at hge
          have h2le : 2 ≤ (ℓ - 1) * (m - ℓ) := by
            have := Nat.mul_le_mul (by omega : 2 ≤ ℓ - 1) (by omega : 2 ≤ m - ℓ); omega
          calc q ^ (ℓ * (m - ℓ) - 2) * (q ^ 2 + 1)
              = q ^ (m - ℓ) * (q ^ ((ℓ - 1) * (m - ℓ) - 2) * (q ^ 2 + 1)) := by
                rw [← mul_assoc, ← pow_add]; congr 2; omega
            _ ≤ q ^ (m - ℓ) * hammingNorm (grassmannEval bW (by omega) f₂') :=
                Nat.mul_le_mul_left _ hge
    · push Not at hcase1
      rcases eq_or_lt_of_le hm with hm_eq | hm_gt
      · obtain rfl : m = ℓ + 2 := hm_eq.symm
        rcases eq_or_lt_of_le hℓ with rfl | hℓ3
        · obtain ⟨r, hr⟩ := even_bivectorRank f
          have hle : bivectorRank f ≤ 4 := by
            rw [bivectorRank_def]
            exact (Submodule.finrank_le _).trans_eq (hdimU.trans (by norm_num))
          have hne0 : bivectorRank f ≠ 0 := mt (bivectorRank_eq_zero_iff f).mp hf
          rcases show bivectorRank f = 2 ∨ bivectorRank f = 4 by omega with h2 | h4
          · left; exact hammingNorm_grassmannEval_of_isDecomposable b (by decide : 2 ≤ 4)
              ((bivectorRank_eq_two_iff_isDecomposable f).mp h2)
          · right; simpa using (hammingNorm_grassmannEval_bivectorRank_four_dim_four b h4).ge
        · right; exact le_of_lt (second_min_lt_of_m_eq_add_two hℓ3 b hcase1)
      · by_cases hexW : ∃ (W : Submodule F U) (_hdimW : Module.finrank F W = m - 1),
            (Finset.univ.filter (fun L : Grassmannian F ℓ W ↦
              evalOnBasis b (by omega) f
                (pluckerRep (L.map W.subtype W.injective_subtype)) ≠ 0)).card =
              q ^ (ℓ * (m - 1 - ℓ))
        · obtain ⟨W, hdimW, hW_min⟩ := hexW
          exact weight_gap_of_exists_hyperplane_min hℓ hm b W hdimW hW_min
        · push Not at hexW
          have hW_ge : ∀ W : Submodule F U, Module.finrank F W = m - 1 →
              q ^ (ℓ * (m - 1 - ℓ) - 2) * (q ^ 2 + 1) ≤
                (Finset.univ.filter (fun L : Grassmannian F ℓ W ↦
                  evalOnBasis b (by omega) f
                    (pluckerRep (L.map W.subtype W.injective_subtype)) ≠ 0)).card := by
            intro W hdimW
            obtain ⟨bW, e_m, f₁, f₂, he_m, hf_eq, hwt_f₁⟩ :=
              exists_hyperplane_eval_decomp (by omega) b W hdimW f
            have hne_f₁' := hyperplane_f1_ne_zero (by omega) b W bW he_m f₁ f₂ hf_eq
              (hcase1 W hdimW)
            have hih := @ih (m - 1 + ℓ) (by omega) W _ _ _ ℓ (m - 1) rfl hℓ (by omega) bW _ hne_f₁'
            rw [Finset.filter_congr_decidable, ← hwt_f₁]
            exact hih.resolve_left (fun hmin ↦ hexW W hdimW (by
              rw [Finset.filter_congr_decidable, ← hwt_f₁]; exact hmin))
          right; exact le_of_lt (second_min_lt_of_forall_hyperplane_ge hℓ (by omega) b hW_ge)

/-- **Datta–Dutta Theorem 4.10 (weight gap)**: for $2 \le \ell$ and $\ell + 2 \le m$, any nonzero
codeword $c_f \in C(\ell, m)$ has either minimum weight $q^{\ell(m-\ell)}$ or weight at least
$q^{\ell(m-\ell) - 2}(q^2 + 1)$. -/
theorem no_grassmannEval_weight_between_min_and_second_min {F : Type u} {V : Type v}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m)
    (b : Module.Basis (Fin m) F V) {f : ⋀[F]^(m - ℓ) V} (hf : f ≠ 0) :
    hammingNorm (grassmannEval b (by omega) f) = Fintype.card F ^ (ℓ * (m - ℓ)) ∨
      Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1) ≤
        hammingNorm (grassmannEval b (by omega) f) :=
  dattaDutta_weight_gap_aux (m + ℓ) rfl hℓ hm b hf

/-- **Datta–Dutta Theorem 4.10 (Case 2 hyperplane minimum-weight witness)**: if
$\mathrm{wt}(c_f) = q^{\ell(m-\ell) - 2}(q^2 + 1)$ and $G(\ell, W) \not\subseteq V(f)$ for every
hyperplane $W \le V$, then there exists a hyperplane $W$ on which the restriction of $c_f$ (i.e.,
$c_{f_1} \in C(\ell, m - 1)$) has minimum weight $q^{\ell(m - 1 - \ell)}$. -/
theorem exists_hyperplane_min_weight_of_second_min {F : Type u} {V : Type v}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m)
    (b : Module.Basis (Fin m) F V) {f : ⋀[F]^(m - ℓ) V}
    (hwt : hammingNorm (grassmannEval b (by omega) f) =
      Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1))
    (hno : ∀ W : Submodule F V, Module.finrank F W = m - 1 →
      ∃ L : Grassmannian F ℓ W,
        evalOnBasis b (by omega) f (pluckerRep (L.map W.subtype W.injective_subtype)) ≠ 0) :
    ∃ (W : Submodule F V) (_hdimW : Module.finrank F W = m - 1)
      (bW : Module.Basis (Fin (m - 1)) F W) (e_m : V)
      (f₁ : ⋀[F]^(m - ℓ - 1) W) (f₂ : ⋀[F]^(m - ℓ) W),
      e_m ∉ W ∧
      f = LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
            (TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - ℓ - 1)
              (exteriorPower.map (m - ℓ - 1) W.subtype f₁)) +
          exteriorPower.map (m - ℓ) W.subtype f₂ ∧
      hammingNorm (grassmannEval bW (by omega : ℓ ≤ m - 1)
        (LinearEquiv.ofEq _ _
          (congrArg (⋀[F]^· W) (by omega : m - ℓ - 1 = (m - 1) - ℓ)) f₁)) =
        Fintype.card F ^ (ℓ * (m - 1 - ℓ)) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  rcases eq_or_lt_of_le hm with hm_eq | hm_gt
  · obtain rfl : m = ℓ + 2 := hm_eq.symm
    rcases eq_or_lt_of_le hℓ with rfl | hℓ3
    · let emb : Fin 3 → Fin (2 + 2) := fun i ↦ ⟨i.1, by omega⟩
      have hemb : Function.Injective emb := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
      let W : Submodule F V := Submodule.span F (Set.range (b ∘ emb))
      have hdimW : Module.finrank F W = 2 + 2 - 1 := by
        rw [finrank_span_eq_card (b.linearIndependent.comp emb hemb), Fintype.card_fin]
      obtain ⟨bW, e_m, f₁, f₂, he_m, hf_eq, _⟩ :=
        exists_hyperplane_eval_decomp (by decide : 2 < 2 + 2) b W hdimW f
      have hne_f₁' := hyperplane_f1_ne_zero (by decide : 2 < 2 + 2) b W bW he_m f₁ f₂ hf_eq
        (hno W hdimW)
      have hdec := isDecomposable_of_degree_one hne_f₁'
      refine ⟨W, hdimW, bW, e_m, f₁, f₂, he_m, hf_eq, ?_⟩
      exact hammingNorm_grassmannEval_of_isDecomposable bW (by decide : 2 ≤ 2 + 2 - 1) hdec
    · exfalso
      have hstrict := second_min_lt_of_m_eq_add_two hℓ3 b hno
      rw [hwt] at hstrict
      exact lt_irrefl _ hstrict
  · by_contra hnone
    push Not at hnone
    have hW_ge : ∀ W : Submodule F V, Module.finrank F W = m - 1 →
        Fintype.card F ^ (ℓ * (m - 1 - ℓ) - 2) * (Fintype.card F ^ 2 + 1) ≤
          (Finset.univ.filter (fun L : Grassmannian F ℓ W ↦
            evalOnBasis b (by omega) f
              (pluckerRep (L.map W.subtype W.injective_subtype)) ≠ 0)).card := by
      intro W hdimW
      obtain ⟨bW, e_m, f₁, f₂, he_m, hf_eq, hwt_f₁⟩ :=
        exists_hyperplane_eval_decomp (by omega) b W hdimW f
      have hne_f₁' := hyperplane_f1_ne_zero (by omega) b W bW he_m f₁ f₂ hf_eq (hno W hdimW)
      have hgap := no_grassmannEval_weight_between_min_and_second_min hℓ
        (by omega : ℓ + 2 ≤ m - 1) bW hne_f₁'
      rw [Finset.filter_congr_decidable, ← hwt_f₁]
      exact hgap.resolve_left (fun hmin ↦ hnone W hdimW bW e_m f₁ f₂ he_m hf_eq hmin)
    have hstrict := second_min_lt_of_forall_hyperplane_ge hℓ (by omega : ℓ + 3 ≤ m) b hW_ge
    rw [hwt] at hstrict
    exact lt_irrefl _ hstrict

end DattaDuttaThm410

section LemmaD

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma span_image_inf_span_image {n : ℕ} {v : Fin n → V} (hv : LinearIndependent F v)
    (S T : Finset (Fin n)) :
    Submodule.span F (v '' (S : Set (Fin n))) ⊓ Submodule.span F (v '' (T : Set (Fin n))) =
      Submodule.span F (v '' ((S ∩ T : Finset (Fin n)) : Set (Fin n))) := by
  classical
  refine le_antisymm ?_ (le_inf
    (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
    (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right))))
  rintro x ⟨hxS, hxT⟩
  have hS_range : v '' (S : Set (Fin n)) = Set.range (fun i : S ↦ v i.1) := by ext y; simp
  have hT_range : v '' (T : Set (Fin n)) = Set.range (fun i : T ↦ v i.1) := by ext y; simp
  change x ∈ Submodule.span F (v '' (S : Set (Fin n))) at hxS
  change x ∈ Submodule.span F (v '' (T : Set (Fin n))) at hxT
  rw [hS_range, Submodule.mem_span_range_iff_exists_fun F] at hxS
  rw [hT_range, Submodule.mem_span_range_iff_exists_fun F] at hxT
  obtain ⟨c₁, hc₁⟩ := hxS
  obtain ⟨c₂, hc₂⟩ := hxT
  let d₁ : Fin n → F := fun i ↦ if hi : i ∈ S then c₁ ⟨i, hi⟩ else 0
  let d₂ : Fin n → F := fun i ↦ if hi : i ∈ T then c₂ ⟨i, hi⟩ else 0
  have hx1 : ∑ i : Fin n, d₁ i • v i = x := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [d₁, hi],
      ← Finset.sum_coe_sort S fun i ↦ d₁ i • v i, ← hc₁]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [d₁, i.2]
  have hx2 : ∑ i : Fin n, d₂ i • v i = x := by
    rw [← Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ by simp [d₂, hi],
      ← Finset.sum_coe_sort T fun i ↦ d₂ i • v i, ← hc₂]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [d₂, i.2]
  have hdiff : ∑ i : Fin n, (d₁ i - d₂ i) • v i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hx1, hx2, sub_self]
  have hd : ∀ i : Fin n, d₁ i = d₂ i := fun i ↦
    sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hv) _ hdiff i)
  have hxST : x = ∑ i ∈ S ∩ T, d₁ i • v i := by
    rw [← hx1]
    symm
    refine Finset.sum_subset (Finset.subset_univ (S ∩ T)) fun i _ hi ↦ ?_
    rw [Finset.mem_inter, not_and_or] at hi
    rcases hi with hiS | hiT
    · simp [d₁, hiS]
    · rw [hd i]; simp [d₂, hiT]
  rw [hxST]
  exact Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)

private lemma isDecomposable_map_subtype {W : Submodule F V} {k : ℕ} {g : ⋀[F]^k W}
    (hg : IsDecomposable g) : IsDecomposable (exteriorPower.map k W.subtype g) := by
  obtain ⟨c, u, hu, rfl⟩ := (isDecomposable_iff_exists_units_smul_linearIndependent g).mp hg
  rw [map_smul, exteriorPower.map_apply_ιMulti]
  exact (isDecomposable_ιMulti_of_linearIndependent (hu.map' W.subtype W.ker_subtype)).smul
    c.ne_zero

private def headAppendPair (k n : ℕ) (hk : k ≤ n) (p : Fin 2 → Fin n) :
    Fin (k + 2) → Fin n :=
  Fin.append (fun i : Fin k ↦ ⟨i.1, lt_of_lt_of_le i.2 hk⟩) p

private lemma headAppendPair_injective {k n : ℕ} (hk : k ≤ n) {p : Fin 2 → Fin n}
    (hp : ∀ j : Fin 2, k ≤ (p j).1) (hp_ne : p 0 ≠ p 1) :
    Function.Injective (headAppendPair k n hk p) := by
  intro a b hab
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left j =>
      have h1 := congrArg Fin.val hab
      simp only [headAppendPair, Fin.append_left] at h1
      congr 1; exact Fin.ext h1
    | right j =>
      exfalso
      have h1 := congrArg Fin.val hab
      simp only [headAppendPair, Fin.append_left, Fin.append_right] at h1
      have := hp j; omega
  | right i =>
    induction b using Fin.addCases with
    | left j =>
      exfalso
      have h1 := congrArg Fin.val hab
      simp only [headAppendPair, Fin.append_left, Fin.append_right] at h1
      have := hp i; omega
    | right j =>
      congr 1
      have h1 : p i = p j := by simpa [headAppendPair] using hab
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact (hp_ne h1).elim | exact (hp_ne h1.symm).elim

private lemma wedge_bivectorRank_four_annihilator_and_nondecomp [FiniteDimensional F V]
    {k : ℕ} {v : Fin (k + 4) → V} (hv : LinearIndependent F v) :
    let f : ⋀[F]^(k + 2) V := exteriorPower.wedge F V k 2
      (exteriorPower.ιMulti F k (fun i : Fin k ↦ v ⟨i.1, by omega⟩))
      (exteriorPower.ιMulti F 2 ![v ⟨k, by omega⟩, v ⟨k + 1, by omega⟩] +
        exteriorPower.ιMulti F 2 ![v ⟨k + 2, by omega⟩, v ⟨k + 3, by omega⟩])
    annihilatorSubspace f = Submodule.span F (Set.range (fun i : Fin k ↦ v ⟨i.1, by omega⟩)) ∧
      ¬ IsDecomposable f := by
  intro f
  let vHead : Fin k → V := fun i ↦ v ⟨i.1, by omega⟩
  let q₁ : Fin 2 → Fin (k + 4) := ![⟨k, by omega⟩, ⟨k + 1, by omega⟩]
  let q₂ : Fin 2 → Fin (k + 4) := ![⟨k + 2, by omega⟩, ⟨k + 3, by omega⟩]
  let emb₁ := headAppendPair k (k + 4) (by omega) q₁
  let emb₂ := headAppendPair k (k + 4) (by omega) q₂
  have hemb₁_inj : Function.Injective emb₁ :=
    headAppendPair_injective (by omega) (fun j ↦ by fin_cases j <;> simp [q₁])
      (fun h ↦ by have := congrArg Fin.val h; simp [q₁] at this)
  have hemb₂_inj : Function.Injective emb₂ :=
    headAppendPair_injective (by omega) (fun j ↦ by fin_cases j <;> simp [q₂])
      (fun h ↦ by have := congrArg Fin.val h; simp [q₂] at this)
  have hcomp₁ : Fin.append vHead (v ∘ q₁) = v ∘ emb₁ := by
    ext i; induction i using Fin.addCases <;> simp [vHead, emb₁, headAppendPair]
  have hcomp₂ : Fin.append vHead (v ∘ q₂) = v ∘ emb₂ := by
    ext i; induction i using Fin.addCases <;> simp [vHead, emb₂, headAppendPair]
  have hp₁ : ![v ⟨k, by omega⟩, v ⟨k + 1, by omega⟩] = v ∘ q₁ := by
    ext j; fin_cases j <;> rfl
  have hp₂ : ![v ⟨k + 2, by omega⟩, v ⟨k + 3, by omega⟩] = v ∘ q₂ := by
    ext j; fin_cases j <;> rfl
  let ω₁ : ⋀[F]^(k + 2) V := exteriorPower.ιMulti F (k + 2) (v ∘ emb₁)
  let ω₂ : ⋀[F]^(k + 2) V := exteriorPower.ιMulti F (k + 2) (v ∘ emb₂)
  have hf_sum : f = ω₁ + ω₂ := by
    dsimp only [f]
    rw [hp₁, hp₂, map_add, exteriorPower.wedge_ιMulti, exteriorPower.wedge_ιMulti, hcomp₁, hcomp₂]
  have h₁ : IsDecomposable ω₁ := isDecomposable_ιMulti_of_linearIndependent (hv.comp _ hemb₁_inj)
  have h₂ : IsDecomposable ω₂ := isDecomposable_ιMulti_of_linearIndependent (hv.comp _ hemb₂_inj)
  let S₁ : Finset (Fin (k + 4)) := Finset.univ.image emb₁
  let S₂ : Finset (Fin (k + 4)) := Finset.univ.image emb₂
  have hann₁ : annihilatorSubspace ω₁ = Submodule.span F (v '' (S₁ : Set (Fin (k + 4)))) := by
    rw [annihilatorSubspace_ιMulti (hv.comp _ hemb₁_inj), Set.range_comp]; simp [S₁]
  have hann₂ : annihilatorSubspace ω₂ = Submodule.span F (v '' (S₂ : Set (Fin (k + 4)))) := by
    rw [annihilatorSubspace_ιMulti (hv.comp _ hemb₂_inj), Set.range_comp]; simp [S₂]
  have hS_inter : S₁ ∩ S₂ = Finset.univ.image (fun i : Fin k ↦ ⟨i.1, by omega⟩) := by
    ext r
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      induction a using Fin.addCases with
      | left j => exact ⟨j, by simpa [emb₁, headAppendPair] using ha⟩
      | right j =>
        exfalso
        have hr1 : k ≤ r.1 ∧ r.1 ≤ k + 1 := by
          rw [← ha]; fin_cases j <;> simp [emb₁, headAppendPair, q₁]
        induction b using Fin.addCases with
        | left j' =>
          have hval := congrArg Fin.val hb
          simp only [emb₂, headAppendPair, Fin.append_left] at hval; omega
        | right j' =>
          have hr2 : k + 2 ≤ r.1 := by
            rw [← hb]; fin_cases j' <;> simp [emb₂, headAppendPair, q₂]
          omega
    · rintro ⟨j, rfl⟩
      exact ⟨⟨Fin.castAdd 2 j, by simp [emb₁, headAppendPair]⟩,
        ⟨Fin.castAdd 2 j, by simp [emb₂, headAppendPair]⟩⟩
  have hinf : annihilatorSubspace ω₁ ⊓ annihilatorSubspace ω₂ =
      Submodule.span F (Set.range vHead) := by
    rw [hann₁, hann₂, span_image_inf_span_image hv, hS_inter]
    congr 1; ext x; simp [vHead]
  have hdim_inf : Module.finrank F ↥(annihilatorSubspace ω₁ ⊓ annihilatorSubspace ω₂) = k := by
    rw [hinf]
    change Module.finrank F
      ↥(Submodule.span F (Set.range (v ∘ fun i : Fin k ↦ ⟨i.1, by omega⟩))) = k
    rw [finrank_span_eq_card (hv.comp _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))), Fintype.card_fin]
  have hres := annihilatorSubspace_add_eq_inf_of_isDecomposable h₁ h₂ (by omega)
  have hnd := not_isDecomposable_add_of_finrank_inf_le h₁ h₂ (by omega)
  exact ⟨by rw [hf_sum, hres.2, hinf], by rw [hf_sum]; exact hnd⟩

/-- **Lemma 4.2 (`d`), part 1**: for linearly independent $v_0, \dots, v_{k+3}$ and
$f = (v_0 \wedge \dots \wedge v_{k-1}) \wedge (v_k \wedge v_{k+1} + v_{k+2} \wedge v_{k+3})$,
the annihilator subspace $V_f$ equals $\mathrm{span}(v_0, \dots, v_{k-1})$. -/
theorem annihilatorSubspace_wedge_bivectorRank_four [FiniteDimensional F V]
    {k : ℕ} {v : Fin (k + 4) → V} (hv : LinearIndependent F v) {f : ⋀[F]^(k + 2) V}
    (hf : f = exteriorPower.wedge F V k 2
      (exteriorPower.ιMulti F k (fun i : Fin k ↦ v ⟨i.1, by omega⟩))
      (exteriorPower.ιMulti F 2 ![v ⟨k, by omega⟩, v ⟨k + 1, by omega⟩] +
        exteriorPower.ιMulti F 2 ![v ⟨k + 2, by omega⟩, v ⟨k + 3, by omega⟩])) :
    annihilatorSubspace f =
      Submodule.span F (Set.range (fun i : Fin k ↦ v ⟨i.1, by omega⟩)) := by
  rw [hf]; exact (wedge_bivectorRank_four_annihilator_and_nondecomp hv).1

/-- **Lemma 4.2 (`d`), part 2**: for linearly independent $v_0, \dots, v_{k+3}$ and
$f = (v_0 \wedge \dots \wedge v_{k-1}) \wedge (v_k \wedge v_{k+1} + v_{k+2} \wedge v_{k+3})$,
$f \wedge x$ is completely decomposable if and only if
$x \in (V_f + \langle v_k, v_{k+1}, v_{k+2}, v_{k+3} \rangle) \setminus V_f$. -/
theorem isDecomposable_wedgeVec_of_bivectorRank_four_iff [FiniteDimensional F V]
    {k : ℕ} {v : Fin (k + 4) → V} (hv : LinearIndependent F v) {f : ⋀[F]^(k + 2) V}
    (hf : f = exteriorPower.wedge F V k 2
      (exteriorPower.ιMulti F k (fun i : Fin k ↦ v ⟨i.1, by omega⟩))
      (exteriorPower.ιMulti F 2 ![v ⟨k, by omega⟩, v ⟨k + 1, by omega⟩] +
        exteriorPower.ιMulti F 2 ![v ⟨k + 2, by omega⟩, v ⟨k + 3, by omega⟩]))
    (x : V) :
    IsDecomposable (wedgeVec f x) ↔
      x ∈ annihilatorSubspace f ⊔
          Submodule.span F
            {v ⟨k, by omega⟩, v ⟨k + 1, by omega⟩, v ⟨k + 2, by omega⟩,
              v ⟨k + 3, by omega⟩} ∧
        x ∉ annihilatorSubspace f := by
  have hann := annihilatorSubspace_wedge_bivectorRank_four hv hf
  let S := Submodule.span F (Set.range v)
  have hS_eq : annihilatorSubspace f ⊔
      Submodule.span F
        {v ⟨k, by omega⟩, v ⟨k + 1, by omega⟩, v ⟨k + 2, by omega⟩, v ⟨k + 3, by omega⟩} = S := by
    rw [hann, ← Submodule.span_union]
    congr 1; ext y
    simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨i, rfl⟩ | rfl | rfl | rfl | rfl) <;> exact Set.mem_range_self _
    · rintro ⟨i, rfl⟩
      by_cases hi : i.1 < k
      · exact Or.inl ⟨⟨i.1, hi⟩, rfl⟩
      · have hcases : i.1 = k ∨ i.1 = k + 1 ∨ i.1 = k + 2 ∨ i.1 = k + 3 := by omega
        rcases hcases with h | h | h | h
        · exact Or.inr (Or.inl (congrArg v (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inl (congrArg v (Fin.ext h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg v (Fin.ext h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg v (Fin.ext h)))))
  rw [hS_eq]
  refine ⟨fun hdec ↦ ?_, fun ⟨hxS, hx_not⟩ ↦ ?_⟩
  · have hx_not : x ∉ annihilatorSubspace f := fun hmem ↦
      hdec.ne_zero ((mem_annihilatorSubspace_iff f x).mp hmem)
    refine ⟨?_, hx_not⟩
    by_contra hxS
    let u : Fin ((k + 1) + 4) → V := Fin.cons x v
    have hux : LinearIndependent F u := linearIndependent_finCons.mpr ⟨hv, hxS⟩
    let g : ⋀[F]^((k + 1) + 2) V := exteriorPower.wedge F V (k + 1) 2
      (exteriorPower.ιMulti F (k + 1) (fun i : Fin (k + 1) ↦ u ⟨i.1, by omega⟩))
      (exteriorPower.ιMulti F 2 ![u ⟨k + 1, by omega⟩, u ⟨k + 2, by omega⟩] +
        exteriorPower.ιMulti F 2 ![u ⟨k + 3, by omega⟩, u ⟨k + 4, by omega⟩])
    have hhead : (fun i : Fin (k + 1) ↦ u ⟨i.1, by omega⟩) =
        Fin.cons x (fun i : Fin k ↦ v ⟨i.1, by omega⟩) := by
      ext i; induction i using Fin.cases <;> rfl
    have hp₁ : ![u ⟨k + 1, by omega⟩, u ⟨k + 2, by omega⟩] =
        ![v ⟨k, by omega⟩, v ⟨k + 1, by omega⟩] := by
      ext j; fin_cases j <;> rfl
    have hp₂ : ![u ⟨k + 3, by omega⟩, u ⟨k + 4, by omega⟩] =
        ![v ⟨k + 2, by omega⟩, v ⟨k + 3, by omega⟩] := by
      ext j; fin_cases j <;> rfl
    have hg_mul :
        (g : ExteriorAlgebra F V) = ExteriorAlgebra.ι F x * (f : ExteriorAlgebra F V) := by
      dsimp only [g]
      rw [hp₁, hp₂, hhead, ← TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti,
        exteriorPower.coe_wedge, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply,
        mul_assoc, ← exteriorPower.coe_wedge, ← hf]
    have hg_eq : g = LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : k + 3 = (k + 1) + 2))
        ((-1 : F) ^ (k + 2) • wedgeVec f x) := by
      apply Subtype.ext
      rw [coe_linearEquiv_ofEq_exteriorPower (by omega : k + 3 = (k + 1) + 2), SetLike.val_smul,
        coe_wedgeVec_apply, ← ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul f.2 x, hg_mul]
    have hg_dec : IsDecomposable g := by
      rw [hg_eq]
      exact (isDecomposable_ofEq_iff (by omega : k + 3 = (k + 1) + 2) _).mpr
        (hdec.smul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    exact (wedge_bivectorRank_four_annihilator_and_nondecomp hux).2 hg_dec
  · let vS : Fin (k + 4) → S := fun i ↦ ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
    have hvS : LinearIndependent F vS := (hv.of_comp S.subtype : LinearIndependent F vS)
    have hdimS : Module.finrank F S = k + 4 := by
      rw [finrank_span_eq_card hv, Fintype.card_fin]
    let fS : ⋀[F]^(k + 2) S := exteriorPower.wedge F S k 2
      (exteriorPower.ιMulti F k (fun i : Fin k ↦ vS ⟨i.1, by omega⟩))
      (exteriorPower.ιMulti F 2 ![vS ⟨k, by omega⟩, vS ⟨k + 1, by omega⟩] +
        exteriorPower.ιMulti F 2 ![vS ⟨k + 2, by omega⟩, vS ⟨k + 3, by omega⟩])
    have hfS_map : exteriorPower.map (k + 2) S.subtype fS = f := by
      dsimp only [fS]
      rw [hf, ← exteriorPower.wedge_map_apply, map_add, exteriorPower.map_apply_ιMulti,
        exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
      refine congrArg (exteriorPower.wedge F V k 2
        (exteriorPower.ιMulti F k (fun i : Fin k ↦ v ⟨i.1, by omega⟩)))
        (congrArg₂ (· + ·) ?_ ?_) <;> (congr 1; ext j; fin_cases j <;> rfl)
    let xS : S := ⟨x, hxS⟩
    have hwx_map : wedgeVec f x = exteriorPower.map (k + 3) S.subtype (wedgeVec fS xS) := by
      apply Subtype.ext
      rw [coe_wedgeVec_apply, exteriorPower.coe_map, coe_wedgeVec_apply, map_mul,
        ← exteriorPower.coe_map, hfS_map, ExteriorAlgebra.map_apply_ι]
      rfl
    have hne : wedgeVec fS xS ≠ 0 := fun h0 ↦ hx_not (by
      rw [mem_annihilatorSubspace_iff, hwx_map, h0, map_zero])
    have hdecS : IsDecomposable (wedgeVec fS xS) :=
      isDecomposable_of_succ_eq_finrank (by rw [hdimS]) hne
    rw [hwx_map]
    exact isDecomposable_map_subtype hdecS

end LemmaD

end Papers.arxiv_2609_04916

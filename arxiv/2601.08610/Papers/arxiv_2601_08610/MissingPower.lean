module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Guo, Panos Toulis, Yuhao Wang,
   "Finite-sample Valid Permutation Inference under Multi-way Clustering", arXiv:2601.08610
   (v2), https://arxiv.org/abs/2601.08610. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08610.BicliqueGraph
public import Papers.arxiv_2601_08610.MissingTest
public import Papers.arxiv_2601_08610.PowerAsymptotics
public import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Asymptotic Power of Conditional Permutation Testing Under MCAR Missing Data

This module formalizes Theorem 5 from Appendix A.2 and Appendix I.2 of Guo, Toulis, and
Wang (2026), *Finite-sample Valid Permutation Inference under Multi-way Clustering*
(`arXiv:2601.08610v2`).

## Main declarations

* `restrictRandomEffectsSpace`: Sub-array projection `RandomEffectsSpace n → RandomEffectsSpace s`
  induced by row/column index sets `I, J ⊆ Fin n` of cardinality `s` via `Finset.equivFin`.
* `measurePreserving_restrictRandomEffectsSpace`: Product-measure preservation for
  `restrictRandomEffectsSpace` from `randomEffectsMeasure (n := n)` to
  `randomEffectsMeasure (n := s)`.
* `singleBlockEquiv`, `iptPValue_singleBlock_eq`, `singleBlockCiptPValue`,
  `singleBlockCiptPValue_eq_dyadic`: Exact reduction of Procedure 2 on a single balanced fully
  observed block `(I, J)` of side `s` to Procedure 1 on the `s × s` dyadic array.
* `thm5_power_miss_lt_one`, `thm5_power_miss_eq_one`, `thm5_power_miss_cond_lt_one`,
  `thm5_power_miss_cond_eq_one`: Theorem 5 for general
  $\rho_n \in (0, 1)$, both in joint product probability and conditional on `(X, D)`.
* `thm5_power_miss_const_lt_one`, `thm5_power_miss_const_eq_one`:
  Constant missingness $\rho \in (0, 1)$ (Scenario (i)) specializations.
* `nonvacuity_thm5_power_miss_rademacher`: Joint non-vacuity witness for Theorem 5 on Rademacher
  random effects with $\rho = 1/2$, $t = 0$, $p = 1$, $K = 1$, $\beta = 1$.

## Source correspondence

* Appendix A.2 (lines 907–970): Theorem 5,
  Scenario (i) constant missingness probability and Scenarios (ii)–(iii) diminishing missingness.
* Appendix I.2 (lines 1611–1630): Conditioning argument on the
  largest biclique event $\mathcal{E} = \{s_1 \ge s\}$ and reduction to Theorem 2.

## Formalization Notes

* Assumption 4 (lines 397–407) vs Theorem 5:
  the proof uses `IsErrorMomentFinite` directly (implied by `IsErrorMomentAssumption`) without
  invoking simultaneous variance normalization.
* Theorem 5 assumes `s` is divisible by `K + 1`; as in
  `thm2_power_subseq_dvd_*`, the bound here holds uniformly for all sufficiently large biclique
  sizes `s` without requiring `(K + 1) ∣ s`.
-/

public section

namespace Papers.arxiv_2601_08610

open Filter MeasureTheory Matrix ProbabilityTheory Topology TauCeti.Probability
open scoped ENNReal Finset Matrix ProbabilityTheory

/-! ### 1. Product-Measure Restriction on Random-Effects Arrays -/

/-- Projection of an $n \times n$ random-effects sample `ω : RandomEffectsSpace n` onto a
sub-array $I \times J$ with $|I| = |J| = s$, using canonical bijections `Fin s ≃ ↥I` and
`Fin s ≃ ↥J`. -/
noncomputable def restrictRandomEffectsSpace {n s : ℕ} (I J : Finset (Fin n))
    (hI : #I = s) (hJ : #J = s) (ω : RandomEffectsSpace n) : RandomEffectsSpace s :=
  let eI : Fin s ≃ ↥I := (finCongr hI).symm.trans I.equivFin.symm
  let eJ : Fin s ≃ ↥J := (finCongr hJ).symm.trans J.equivFin.symm
  (fun a ↦ ω.1 (eI a).1, fun b ↦ ω.2.1 (eJ b).1, fun p ↦ ω.2.2 ((eI p.1).1, (eJ p.2).1))

theorem restrictRandomEffectsSpace_def {n s : ℕ} (I J : Finset (Fin n))
    (hI : #I = s) (hJ : #J = s) (ω : RandomEffectsSpace n) :
    restrictRandomEffectsSpace I J hI hJ ω =
      (fun a ↦ ω.1 (I.equivFin.symm ((finCongr hI).symm a)).1,
       fun b ↦ ω.2.1 (J.equivFin.symm ((finCongr hJ).symm b)).1,
       fun p ↦ ω.2.2 ((I.equivFin.symm ((finCongr hI).symm p.1)).1,
         (J.equivFin.symm ((finCongr hJ).symm p.2)).1)) := by rfl

/-- Measurability of `restrictRandomEffectsSpace I J hI hJ`. -/
theorem measurable_restrictRandomEffectsSpace {n s : ℕ} (I J : Finset (Fin n))
    (hI : #I = s) (hJ : #J = s) :
    Measurable (restrictRandomEffectsSpace I J hI hJ) := by
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact Measurable.of_eval fun a ↦ (measurable_pi_apply _).comp measurable_fst
  · exact Measurable.of_eval fun b ↦
      (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  · exact Measurable.of_eval fun p ↦
      (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)

/-- Projecting `randomEffectsMeasure (n := n)` onto an $s \times s$ sub-array $I \times J$
preserves the product random-effects law `randomEffectsMeasure (n := s)`. -/
theorem measurePreserving_restrictRandomEffectsSpace {n s : ℕ} (I J : Finset (Fin n))
    (hI : #I = s) (hJ : #J = s) (μ_η μ_ξ μ_ζ : Measure ℝ)
    [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ] [IsProbabilityMeasure μ_ζ] :
    MeasurePreserving (restrictRandomEffectsSpace I J hI hJ)
      (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)
      (randomEffectsMeasure (n := s) μ_η μ_ξ μ_ζ) := by
  let eI : Fin s ↪ Fin n :=
    ⟨fun a ↦ (I.equivFin.symm ((finCongr hI).symm a)).1, fun a₁ a₂ ha ↦
      (finCongr hI).symm.injective (I.equivFin.symm.injective (Subtype.ext ha))⟩
  let eJ : Fin s ↪ Fin n :=
    ⟨fun b ↦ (J.equivFin.symm ((finCongr hJ).symm b)).1, fun b₁ b₂ hb ↦
      (finCongr hJ).symm.injective (J.equivFin.symm.injective (Subtype.ext hb))⟩
  let eIJ : (Fin s × Fin s) ↪ (Fin n × Fin n) :=
    ⟨fun p ↦ (eI p.1, eJ p.2), fun p₁ p₂ hp ↦
      Prod.ext (eI.injective (Prod.mk.inj hp).1) (eJ.injective (Prod.mk.inj hp).2)⟩
  have h1 : MeasurePreserving (fun (x : Fin n → ℝ) (a : Fin s) ↦ x (eI a))
      (Measure.pi fun _ : Fin n ↦ μ_η) (Measure.pi fun _ : Fin s ↦ μ_η) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ_η) eI
  have h2 : MeasurePreserving (fun (x : Fin n → ℝ) (b : Fin s) ↦ x (eJ b))
      (Measure.pi fun _ : Fin n ↦ μ_ξ) (Measure.pi fun _ : Fin s ↦ μ_ξ) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ_ξ) eJ
  have h3 : MeasurePreserving (fun (x : Fin n × Fin n → ℝ) (p : Fin s × Fin s) ↦ x (eIJ p))
      (Measure.pi fun _ : Fin n × Fin n ↦ μ_ζ) (Measure.pi fun _ : Fin s × Fin s ↦ μ_ζ) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n × Fin n ↦ μ_ζ) eIJ
  have hfun : restrictRandomEffectsSpace I J hI hJ =
      Prod.map (fun (x : Fin n → ℝ) (a : Fin s) ↦ x (eI a))
        (Prod.map (fun (x : Fin n → ℝ) (b : Fin s) ↦ x (eJ b))
          (fun (x : Fin n × Fin n → ℝ) (p : Fin s × Fin s) ↦ x (eIJ p))) := rfl
  rw [randomEffectsMeasure_def, randomEffectsMeasure_def, hfun]
  exact h1.prod (h2.prod h3)

/-! ### 2. Single-Block Procedure 2 Reduction to Dyadic Procedure 1 -/

/-- Singleton block family `Fin 1 → Finset (Fin n) × Finset (Fin n)` formed by `(I, J)`. -/
abbrev singleBlockFamily {n : ℕ} (P : Finset (Fin n) × Finset (Fin n)) :
    Fin 1 → Finset (Fin n) × Finset (Fin n) := fun _ ↦ P

theorem singleBlockFamily_def {n : ℕ} (P : Finset (Fin n) × Finset (Fin n)) :
    singleBlockFamily P = fun _ ↦ P := by rfl

theorem singleBlockFamily_apply {n : ℕ} (P : Finset (Fin n) × Finset (Fin n)) (q : Fin 1) :
    singleBlockFamily P q = P := by rfl

/-- When `#I = s` and `#J = s`, the stacked sample size of `singleBlockFamily (I, J)` is `s ^ 2`. -/
theorem blockFamilySize_singleBlockFamily {n s : ℕ} {I J : Finset (Fin n)}
    (hI : #I = s) (hJ : #J = s) :
    blockFamilySize (singleBlockFamily (I, J)) = s ^ 2 := by
  simp [blockFamilySize_def, hI, hJ, sq]

/-- A single fully observed block `(I, J)` forms a disjoint block family under `maskOfSet G`. -/
theorem isDisjointBlockFamily_singleBlock {n : ℕ} {G : Set (Fin n × Fin n)}
    [DecidablePred (· ∈ G)] {I J : Finset (Fin n)}
    (hsub : ((I ×ˢ J : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) ⊆ G) :
    IsDisjointBlockFamily (maskOfSet G) (singleBlockFamily (I, J)) := by
  rw [isDisjointBlockFamily_def]
  refine ⟨fun _ ↦ ?_, fun q q' hqq' ↦ absurd (Subsingleton.elim q q') hqq'⟩
  rw [isFullyObservedBlock_iff_subset_observedSet, observedSet_maskOfSet]
  exact hsub

/-- Equivalence `Fin (blockFamilySize (singleBlockFamily (I, J))) ≃ Fin (s ^ 2)` identifying the
single-block stacked order of Procedure 2 with the lexicographic dyadic order of Procedure 1. -/
noncomputable def singleBlockEquiv {n s : ℕ} {I J : Finset (Fin n)}
    (hI : #I = s) (hJ : #J = s) :
    Fin (blockFamilySize (singleBlockFamily (I, J))) ≃ Fin (s ^ 2) :=
  let e1 : BlockCellIdx (singleBlockFamily (I, J)) ≃ Fin s × Fin s :=
    { toFun := fun c ↦ (finCongr hI (I.equivFin c.2.1),
        finCongr hJ (J.equivFin c.2.2))
      invFun := fun p ↦ ⟨0, I.equivFin.symm ((finCongr hI).symm p.1),
        J.equivFin.symm ((finCongr hJ).symm p.2)⟩
      left_inv := fun ⟨q, i, j⟩ ↦ by
        obtain rfl : q = 0 := Subsingleton.elim q 0
        simp
      right_inv := fun ⟨a, b⟩ ↦ by simp }
  (blockFamilyIdxEquiv (singleBlockFamily (I, J))).symm.trans (e1.trans (dyadicIdxEquiv s))

/-- Action of `singleBlockEquiv hI hJ` on `blockFamilyIdxEquiv` images. -/
theorem singleBlockEquiv_blockFamilyIdxEquiv {n s : ℕ} {I J : Finset (Fin n)}
    (hI : #I = s) (hJ : #J = s) (q : Fin 1) (i : ↥I) (j : ↥J) :
    singleBlockEquiv hI hJ
        (blockFamilyIdxEquiv (singleBlockFamily (I, J)) ⟨q, (i, j)⟩) =
      dyadicIdxEquiv s (finCongr hI (I.equivFin i), finCongr hJ (J.equivFin j)) := by
  obtain rfl : q = 0 := Subsingleton.elim q 0
  unfold singleBlockEquiv
  dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [Equiv.symm_apply_apply]

/-- Restriction of a cell-indexed vector array to `(I, J)` in the $s \times s$ dyadic order. -/
noncomputable def restrictCellArray {n s p : ℕ} (I J : Finset (Fin n)) (hI : #I = s) (hJ : #J = s)
    (x : Fin n → Fin n → Fin p → ℝ) : Matrix (Fin (s ^ 2)) (Fin p) ℝ :=
  dyadicStackMatrix (fun a b l ↦
    x (I.equivFin.symm ((finCongr hI).symm a)).1
      (J.equivFin.symm ((finCongr hJ).symm b)).1 l)

/-- Permutation matrix on `Fin (s ^ 2) → Fin (blockFamilySize (singleBlockFamily (I, J)))`
implementing index reindexing by `singleBlockEquiv`. -/
noncomputable def reindexPermMat {N M : ℕ} (e : Fin N ≃ Fin M) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun a r ↦ if e r = a then 1 else 0

private lemma reindexPermMat_transpose_mul_self {N M : ℕ} (e : Fin N ≃ Fin M) :
    (reindexPermMat e)ᵀ * reindexPermMat e = 1 := by
  ext r₁ r₂
  simp only [Matrix.mul_apply, transpose_apply, reindexPermMat, of_apply, Matrix.one_apply]
  have hsum : (∑ a : Fin M, (if e r₁ = a then (1 : ℝ) else 0) *
      (if e r₂ = a then 1 else 0)) = if e r₂ = e r₁ then 1 else 0 := by
    rw [Finset.sum_eq_single (e r₁)]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ (e r₁)) h
  rw [hsum]; by_cases h : r₁ = r₂ <;> simp [h, eq_comm]

private lemma reindexPermMat_mul_transpose_self {N M : ℕ} (e : Fin N ≃ Fin M) :
    reindexPermMat e * (reindexPermMat e)ᵀ = 1 := by
  ext a₁ a₂
  simp only [Matrix.mul_apply, transpose_apply, reindexPermMat, of_apply, Matrix.one_apply]
  have hsum : (∑ r : Fin N, (if e r = a₁ then (1 : ℝ) else 0) *
      (if e r = a₂ then 1 else 0)) = if a₁ = a₂ then 1 else 0 := by
    rw [Finset.sum_eq_single (e.symm a₁)]
    · simp
    · intro r _ hr
      have hne : e r ≠ a₁ := fun h ↦ hr (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ (e.symm a₁)) h
  exact hsum

private lemma reindexPermMat_mulVec {N M : ℕ} (e : Fin N ≃ Fin M) (v : Fin N → ℝ) (a : Fin M) :
    (reindexPermMat e).mulVec v a = v (e.symm a) := by
  simp only [Matrix.mulVec, dotProduct, reindexPermMat, of_apply]
  rw [Finset.sum_eq_single (e.symm a)]
  · simp
  · intro r _ hr
    have hne : e r ≠ a := fun h ↦ hr (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ (e.symm a)) h

private lemma reindexPermMat_transpose_mulVec {N M : ℕ} (e : Fin N ≃ Fin M) (w : Fin M → ℝ)
    (r : Fin N) : (reindexPermMat e)ᵀ.mulVec w r = w (e r) := by
  simp only [Matrix.mulVec, dotProduct, transpose_apply, reindexPermMat, of_apply]
  rw [Finset.sum_eq_single (e r)]
  · simp
  · intro a _ ha; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ (e r)) h

private lemma reindexPermMat_mul_matrix {N M p : ℕ} (e : Fin N ≃ Fin M)
    (A : Matrix (Fin N) (Fin p) ℝ) :
    reindexPermMat e * A = Matrix.of fun a l ↦ A (e.symm a) l := by
  ext a l
  change ((reindexPermMat e).mulVec fun r ↦ A r l) a = _
  rw [reindexPermMat_mulVec]; rfl

private lemma finCongr_symm_subarrayAlgPerm {n s K : ℕ} (S : Finset (Fin n)) (hS : #S = s)
    (τ₀ : Equiv.Perm (Fin #S)) (k : Fin (K + 1)) (u : Fin s) :
    finCongr hS (S.equivFin (subarrayAlgPerm S K τ₀ k
      (S.equivFin.symm ((finCongr hS).symm u)))) =
      algConstructPerm K ((finCongr hS).symm.trans (τ₀.trans (finCongr hS))) k u := by
  subst hS
  rw [subarrayAlgPerm_def, algConstructPerm_def]
  simp

private lemma singleBlockEquiv_ciptBlockPerm {n s K : ℕ} {I J : Finset (Fin n)}
    (hI : #I = s) (hJ : #J = s) (π₀ : Equiv.Perm (Fin #I)) (σ₀ : Equiv.Perm (Fin #J))
    (k : Fin (K + 1)) (a : Fin (s ^ 2)) :
    singleBlockEquiv hI hJ
        (ciptBlockPerm (singleBlockFamily (I, J)) K (fun _ ↦ π₀) (fun _ ↦ σ₀) k
          ((singleBlockEquiv hI hJ).symm a)) =
      dyadicIndexPerm
        (algConstructPerm K ((finCongr hI).symm.trans (π₀.trans (finCongr hI))) k)
        (algConstructPerm K ((finCongr hJ).symm.trans (σ₀.trans (finCongr hJ))) k) a := by
  let F := singleBlockFamily (I, J)
  let i₀ : ↥(F 0).1 := I.equivFin.symm ((finCongr hI).symm ((dyadicIdxEquiv s).symm a).1)
  let j₀ : ↥(F 0).2 := J.equivFin.symm ((finCongr hJ).symm ((dyadicIdxEquiv s).symm a).2)
  have ha_symm : (singleBlockEquiv hI hJ).symm a = blockFamilyIdxEquiv F ⟨0, (i₀, j₀)⟩ := rfl
  change singleBlockEquiv hI hJ
    (ciptBlockPerm F K (fun _ ↦ π₀) (fun _ ↦ σ₀) k ((singleBlockEquiv hI hJ).symm a)) = _
  rw [ha_symm, ciptBlockPerm_blockFamilyIdxEquiv]
  dsimp only [F, singleBlockFamily]
  rw [singleBlockEquiv_blockFamilyIdxEquiv]
  simp only [i₀, j₀, finCongr_symm_subarrayAlgPerm, dyadicIndexPerm_def, Equiv.trans_apply,
    Equiv.prodCongr_apply]; rfl

private lemma reindexPermMat_mul_permMat {n s K : ℕ} {I J : Finset (Fin n)}
    (hI : #I = s) (hJ : #J = s) (π₀ : Equiv.Perm (Fin #I)) (σ₀ : Equiv.Perm (Fin #J))
    (k : Fin (K + 1)) :
    let e := singleBlockEquiv hI hJ
    let π' := (finCongr hI).symm.trans (π₀.trans (finCongr hI))
    let σ' := (finCongr hJ).symm.trans (σ₀.trans (finCongr hJ))
    reindexPermMat e *
        permMat (ciptBlockPerm (singleBlockFamily (I, J)) K (fun _ ↦ π₀) (fun _ ↦ σ₀) k) =
      dyadicPermMat (algConstructPerm K π' k) (algConstructPerm K σ' k) * reindexPermMat e := by
  ext a r
  simp only [Matrix.mul_apply, reindexPermMat, of_apply, permMat_apply, dyadicPermMat_apply]
  have hl : (∑ x : Fin (blockFamilySize (singleBlockFamily (I, J))),
      (if singleBlockEquiv hI hJ x = a then (1 : ℝ) else 0) *
      (if r = ciptBlockPerm (singleBlockFamily (I, J)) K (fun _ ↦ π₀) (fun _ ↦ σ₀) k x
        then 1 else 0)) =
      if r = ciptBlockPerm (singleBlockFamily (I, J)) K (fun _ ↦ π₀) (fun _ ↦ σ₀) k
        ((singleBlockEquiv hI hJ).symm a) then 1 else 0 := by
    rw [Finset.sum_eq_single ((singleBlockEquiv hI hJ).symm a)]
    · simp
    · intro x _ hx
      have hne : singleBlockEquiv hI hJ x ≠ a := fun h ↦
        hx (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ ((singleBlockEquiv hI hJ).symm a)) h
  have hr : (∑ b : Fin (s ^ 2),
      (if b = dyadicIndexPerm
          (algConstructPerm K ((finCongr hI).symm.trans (π₀.trans (finCongr hI))) k)
          (algConstructPerm K ((finCongr hJ).symm.trans (σ₀.trans (finCongr hJ))) k) a
        then (1 : ℝ) else 0) *
      (if singleBlockEquiv hI hJ r = b then 1 else 0)) =
      if singleBlockEquiv hI hJ r = dyadicIndexPerm
          (algConstructPerm K ((finCongr hI).symm.trans (π₀.trans (finCongr hI))) k)
          (algConstructPerm K ((finCongr hJ).symm.trans (σ₀.trans (finCongr hJ))) k) a
        then 1 else 0 := by
    rw [Finset.sum_eq_single (singleBlockEquiv hI hJ r)]
    · simp [@eq_comm _ (singleBlockEquiv hI hJ r)]
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ (singleBlockEquiv hI hJ r)) h
  rw [hl, hr]
  by_cases h : singleBlockEquiv hI hJ r = dyadicIndexPerm
      (algConstructPerm K ((finCongr hI).symm.trans (π₀.trans (finCongr hI))) k)
      (algConstructPerm K ((finCongr hJ).symm.trans (σ₀.trans (finCongr hJ))) k) a
  · have hr' : r = ciptBlockPerm (singleBlockFamily (I, J)) K (fun _ ↦ π₀) (fun _ ↦ σ₀) k
        ((singleBlockEquiv hI hJ).symm a) := by
      apply (singleBlockEquiv hI hJ).injective
      rw [singleBlockEquiv_ciptBlockPerm]
      exact h
    rw [ite_eq_left hr', ite_eq_left h]
  · have hr' : r ≠ ciptBlockPerm (singleBlockFamily (I, J)) K (fun _ ↦ π₀) (fun _ ↦ σ₀) k
        ((singleBlockEquiv hI hJ).symm a) := by
      intro h'; apply h
      rw [h', singleBlockEquiv_ciptBlockPerm]
    rw [ite_eq_right hr', ite_eq_right h]

/-- Transporting an orthonormal $s^2 \times r$ matrix `V_dyad` back to the single-block stacked
space preserves `IsPartiallingOutMatrix` and `iptPValue` on `singleBlockFamily (I, J)`. -/
theorem isPartiallingOutMatrix_transport_singleBlock {n s p r K : ℕ} {I J : Finset (Fin n)}
    (hI : #I = s) (hJ : #J = s) (x : Fin n → Fin n → Fin p → ℝ)
    (π₀ : Equiv.Perm (Fin #I)) (σ₀ : Equiv.Perm (Fin #J)) (k : Fin K)
    {V_dyad : Matrix (Fin (s ^ 2)) (Fin r) ℝ}
    (hV : IsPartiallingOutMatrix (restrictCellArray I J hI hJ x)
      (dyadicPermMatrix
        (algConstructPerm K ((finCongr hI).symm.trans (π₀.trans (finCongr hI))) k.succ)
        (algConstructPerm K ((finCongr hJ).symm.trans (σ₀.trans (finCongr hJ))) k.succ)
        (restrictCellArray I J hI hJ x))
      V_dyad) :
    IsPartiallingOutMatrix
      (blockStackMatrix (singleBlockFamily (I, J)) x)
      (permMatrix (ciptBlockPerm (singleBlockFamily (I, J)) K
        (fun _ ↦ π₀) (fun _ ↦ σ₀) k.succ) (blockStackMatrix (singleBlockFamily (I, J)) x))
      ((reindexPermMat (singleBlockEquiv hI hJ))ᵀ * V_dyad) := by
  let e := singleBlockEquiv hI hJ
  let P_re := reindexPermMat e
  let X_F := blockStackMatrix (singleBlockFamily (I, J)) x
  let X_dyad := restrictCellArray I J hI hJ x
  let g_k := ciptBlockPerm (singleBlockFamily (I, J)) K (fun _ ↦ π₀) (fun _ ↦ σ₀) k.succ
  let π' := (finCongr hI).symm.trans (π₀.trans (finCongr hI))
  let σ' := (finCongr hJ).symm.trans (σ₀.trans (finCongr hJ))
  have hX_eq : P_re * X_F = X_dyad := by
    rw [reindexPermMat_mul_matrix]
    ext a l
    change blockStackMatrix (singleBlockFamily (I, J)) x (e.symm a) l =
      dyadicStackMatrix (fun u v m ↦ x (I.equivFin.symm ((finCongr hI).symm u)).1
        (J.equivFin.symm ((finCongr hJ).symm v)).1 m) a l
    have he_symm : e.symm a = blockFamilyIdxEquiv (singleBlockFamily (I, J))
        ⟨0, I.equivFin.symm ((finCongr hI).symm ((dyadicIdxEquiv s).symm a).1),
            J.equivFin.symm ((finCongr hJ).symm ((dyadicIdxEquiv s).symm a).2)⟩ := rfl
    rw [he_symm, blockStackMatrix_apply, Equiv.symm_apply_apply, dyadicStackMatrix_apply]
  refine ⟨?_, ?_, ?_⟩
  · calc (P_reᵀ * V_dyad)ᵀ * (P_reᵀ * V_dyad)
        = V_dyadᵀ * (P_re * P_reᵀ) * V_dyad := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
            ← Matrix.mul_assoc P_re, ← Matrix.mul_assoc]
      _ = V_dyadᵀ * V_dyad := by
          rw [reindexPermMat_mul_transpose_self e, Matrix.mul_one]
      _ = 1 := hV.transpose_mul_self
  · calc (P_reᵀ * V_dyad)ᵀ * X_F
        = V_dyadᵀ * (P_re * X_F) := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = V_dyadᵀ * X_dyad := by rw [hX_eq]
      _ = 0 := hV.transpose_mul_left
  · have hPX : permMatrix g_k X_F = permMat g_k * X_F := (permMat_mul g_k X_F).symm
    have hP_re : P_re * permMat g_k =
        dyadicPermMat (algConstructPerm K π' k.succ) (algConstructPerm K σ' k.succ) * P_re :=
      reindexPermMat_mul_permMat hI hJ π₀ σ₀ k.succ
    calc (P_reᵀ * V_dyad)ᵀ * permMatrix g_k X_F
        = V_dyadᵀ * (P_re * permMat g_k * X_F) := by
          rw [hPX, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
            Matrix.mul_assoc]
      _ = V_dyadᵀ * (dyadicPermMat (algConstructPerm K π' k.succ) (algConstructPerm K σ' k.succ) *
            (P_re * X_F)) := by rw [hP_re, Matrix.mul_assoc]
      _ = V_dyadᵀ * dyadicPermMatrix (algConstructPerm K π' k.succ)
            (algConstructPerm K σ' k.succ) X_dyad := by
          rw [hX_eq, dyadicPermMat_mul]
      _ = 0 := hV.transpose_mul_right

/-- Exact equality between the Procedure 2 randomization $p$-value on the single balanced block
`(I, J)` and the Procedure 1 $p$-value on the restricted $s \times s$ dyadic array. -/
theorem iptPValue_singleBlock_eq {n s p r K : ℕ} [NeZero K] {I J : Finset (Fin n)}
    (hI : #I = s) (hJ : #J = s)
    (x : Fin n → Fin n → Fin p → ℝ)
    (β_D γ : Fin p → ℝ) (b : ℝ) (π₀ : Equiv.Perm (Fin #I)) (σ₀ : Equiv.Perm (Fin #J))
    (V_dyad : Fin K → Matrix (Fin (s ^ 2)) (Fin r) ℝ) (ω_e ω_ε : RandomEffectsSpace n) :
    let F := singleBlockFamily (I, J)
    let e := singleBlockEquiv hI hJ
    let e' := restrictRandomEffectsSpace I J hI hJ ω_e
    let ε' := restrictRandomEffectsSpace I J hI hJ ω_ε
    let X_s := restrictCellArray I J hI hJ x
    let π' := (finCongr hI).symm.trans (π₀.trans (finCongr hI))
    let σ' := (finCongr hJ).symm.trans (σ₀.trans (finCongr hJ))
    let D_F : Matrix (Fin (blockFamilySize F)) (Fin 1) ℝ :=
      Matrix.of fun idx _ ↦
        (∑ l : Fin p, x ((blockFamilyIdxEquiv F).symm idx).2.1.1
            ((blockFamilyIdxEquiv F).symm idx).2.2.1 l * β_D l) +
          randomEffectsError n ω_e ((blockFamilyIdxEquiv F).symm idx).2.1.1
            ((blockFamilyIdxEquiv F).symm idx).2.2.1
    let y_F : Fin (blockFamilySize F) → ℝ :=
      blockStackVec F (fun i j ↦ (∑ l : Fin p, x i j l * γ l) +
        ((∑ l : Fin p, x i j l * β_D l) + randomEffectsError n ω_e i j) * b +
        randomEffectsError n ω_ε i j)
    iptPValue D_F (fun k ↦ (reindexPermMat e)ᵀ * V_dyad k)
        (fun k ↦ permMat (ciptBlockPerm F K (fun _ ↦ π₀) (fun _ ↦ σ₀) k.succ)) y_F =
      iptPValue (dyadicTreatmentMat X_s β_D (randomEffectsVec s e')) V_dyad
        (fun k ↦ dyadicPermMat (algConstructPerm K π' k.succ) (algConstructPerm K σ' k.succ))
        (dyadicOutcomeVec X_s (dyadicTreatmentMat X_s β_D (randomEffectsVec s e')) γ
          (fun _ ↦ b) (randomEffectsVec s ε')) := by
  intro F e e' ε' X_s π' σ' D_F y_F
  let P_re := reindexPermMat e
  let D_s := dyadicTreatmentMat X_s β_D (randomEffectsVec s e')
  let y_s := dyadicOutcomeVec X_s D_s γ (fun _ ↦ b) (randomEffectsVec s ε')
  have hD_eq : P_re * D_F = D_s := by
    rw [reindexPermMat_mul_matrix]
    ext a m
    have he_symm : e.symm a = blockFamilyIdxEquiv (singleBlockFamily (I, J))
        ⟨0, I.equivFin.symm ((finCongr hI).symm ((dyadicIdxEquiv s).symm a).1),
            J.equivFin.symm ((finCongr hJ).symm ((dyadicIdxEquiv s).symm a).2)⟩ := rfl
    change D_F (e.symm a) m = D_s a m
    rw [he_symm]
    dsimp only [D_F, F]
    rw [Matrix.of_apply, Equiv.symm_apply_apply]
    simp only [D_s, dyadicTreatmentMat_apply,
      X_s, restrictCellArray, dyadicStackMatrix_apply, Matrix.mulVec, dotProduct,
      randomEffectsVec_apply, restrictRandomEffectsSpace_def, randomEffectsError_apply, e']
  have hy_eq : P_re.mulVec y_F = y_s := by
    ext a
    rw [reindexPermMat_mulVec]
    have he_symm : e.symm a = blockFamilyIdxEquiv F
        ⟨0, I.equivFin.symm ((finCongr hI).symm ((dyadicIdxEquiv s).symm a).1),
            J.equivFin.symm ((finCongr hJ).symm ((dyadicIdxEquiv s).symm a).2)⟩ := rfl
    rw [he_symm]
    refine (blockStackVec_blockFamilyIdxEquiv (singleBlockFamily (I, J))
      (fun i j ↦ (∑ l : Fin p, x i j l * γ l) +
        ((∑ l : Fin p, x i j l * β_D l) + randomEffectsError n ω_e i j) * b +
        randomEffectsError n ω_ε i j)
      0 (I.equivFin.symm ((finCongr hI).symm ((dyadicIdxEquiv s).symm a).1))
      (J.equivFin.symm ((finCongr hJ).symm ((dyadicIdxEquiv s).symm a).2))).trans ?_
    simp only [y_s, dyadicOutcomeVec_apply, D_s, dyadicTreatmentMat_apply, X_s,
      restrictCellArray, dyadicStackMatrix_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, randomEffectsVec_apply, restrictRandomEffectsSpace_def,
      randomEffectsError_apply, e', ε']
  have hstat_id : ∀ (k : Fin K) (v_F : Fin (blockFamilySize F) → ℝ) (v_s : Fin (s ^ 2) → ℝ),
      P_re.mulVec v_F = v_s →
      partiallingStat D_F (P_reᵀ * V_dyad k) v_F = partiallingStat D_s (V_dyad k) v_s := by
    intro k v_F v_s hv
    have hD_conj : D_Fᵀ * (P_reᵀ * V_dyad k) * (P_reᵀ * V_dyad k)ᵀ =
        D_sᵀ * V_dyad k * (V_dyad k)ᵀ * P_re := by
      calc D_Fᵀ * (P_reᵀ * V_dyad k) * (P_reᵀ * V_dyad k)ᵀ
          = (D_Fᵀ * P_reᵀ * V_dyad k) * ((V_dyad k)ᵀ * P_re) := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc D_Fᵀ]
        _ = (P_re * D_F)ᵀ * V_dyad k * (V_dyad k)ᵀ * P_re := by
            rw [Matrix.transpose_mul, ← Matrix.mul_assoc]
        _ = D_sᵀ * V_dyad k * (V_dyad k)ᵀ * P_re := by rw [hD_eq]
    rw [partiallingStat_def, partiallingStat_def, hD_conj, ← Matrix.mulVec_mulVec, hv]
  have hstat_unperm : ∀ k : Fin K,
      partiallingStat D_F (P_reᵀ * V_dyad k) y_F = partiallingStat D_s (V_dyad k) y_s :=
    fun k ↦ hstat_id k y_F y_s hy_eq
  have hstat_perm : ∀ k : Fin K,
      partiallingStat D_F (P_reᵀ * V_dyad k)
          ((permMat (ciptBlockPerm F K (fun _ ↦ π₀) (fun _ ↦ σ₀) k.succ)).mulVec y_F) =
        partiallingStat D_s (V_dyad k)
          ((dyadicPermMat (algConstructPerm K π' k.succ) (algConstructPerm K σ' k.succ)).mulVec
            y_s) := by
    intro k
    refine hstat_id k _ _ ?_
    rw [Matrix.mulVec_mulVec, reindexPermMat_mul_permMat hI hJ π₀ σ₀ k.succ,
      ← Matrix.mulVec_mulVec, hy_eq]
  have hmin : minorizedStat D_F (fun k ↦ P_reᵀ * V_dyad k) y_F =
      minorizedStat D_s V_dyad y_s := by
    simp only [minorizedStat_def, hstat_unperm]
  dsimp only [P_re, D_s, y_s] at hmin hstat_perm
  rw [iptPValue_def, iptPValue_def]
  simp only [hmin, hstat_perm]

/-- Conjugate a permutation `π : Equiv.Perm (Fin m)` along `h : #I = m` to
`Equiv.Perm (Fin #I)`. -/
def permOnFinsetCard {m : ℕ} {α : Type*} {I : Finset α} (hI : #I = m)
    (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin #I) :=
  (finCongr hI).trans (π.trans (finCongr hI).symm)

private lemma permOnFinsetCard_conj {m : ℕ} {α : Type*} {I : Finset α} (hI : #I = m)
    (π : Equiv.Perm (Fin m)) :
    (finCongr hI).symm.trans ((permOnFinsetCard hI π).trans (finCongr hI)) = π := by
  ext i; simp [permOnFinsetCard]

@[simp]
private lemma permOnFinsetCard_one {m : ℕ} {α : Type*} {I : Finset α} (hI : #I = m) :
    permOnFinsetCard hI (1 : Equiv.Perm (Fin m)) = 1 := by
  ext i; simp [permOnFinsetCard]

/-- Procedure 2 randomization $p$-value evaluated on the single largest
balanced biclique `(I, J) = chooseMaxBalancedBiclique G` of the design graph `G`. -/
noncomputable def singleBlockCiptPValue {n p K : ℕ} [NeZero K]
    (x : Fin n → Fin n → Fin p → ℝ) (β_D γ : Fin p → ℝ) (b : ℝ)
    (π₀ σ₀ : ∀ m : ℕ, Equiv.Perm (Fin m))
    (V_sel : ∀ (m : ℕ), Matrix (Fin (m ^ 2)) (Fin p) ℝ →
      Equiv.Perm (Fin m) → Equiv.Perm (Fin m) →
      Fin K → Matrix (Fin (m ^ 2)) (Fin (m ^ 2 - 2 * p)) ℝ)
    (G : Set (Fin n × Fin n)) (ω_e ω_ε : RandomEffectsSpace n) : ℝ :=
  let I := (chooseMaxBalancedBiclique G).1
  let J := (chooseMaxBalancedBiclique G).2
  let m := maxBalancedBicliqueSize G
  let hI : #I = m := card_fst_chooseMaxBalancedBiclique G
  let hJ : #J = m := card_snd_chooseMaxBalancedBiclique G
  let e := singleBlockEquiv hI hJ
  let F := singleBlockFamily (I, J)
  let X_m := restrictCellArray I J hI hJ x
  let V_dyad := V_sel m X_m (π₀ m) (σ₀ m)
  let D_F : Matrix (Fin (blockFamilySize F)) (Fin 1) ℝ :=
    Matrix.of fun idx _ ↦
      (∑ l : Fin p, x ((blockFamilyIdxEquiv F).symm idx).2.1.1
          ((blockFamilyIdxEquiv F).symm idx).2.2.1 l * β_D l) +
        randomEffectsError n ω_e ((blockFamilyIdxEquiv F).symm idx).2.1.1
          ((blockFamilyIdxEquiv F).symm idx).2.2.1
  let y_F : Fin (blockFamilySize F) → ℝ :=
    blockStackVec F (fun i j ↦ (∑ l : Fin p, x i j l * γ l) +
      ((∑ l : Fin p, x i j l * β_D l) + randomEffectsError n ω_e i j) * b +
      randomEffectsError n ω_ε i j)
  iptPValue D_F (fun k ↦ (reindexPermMat e)ᵀ * V_dyad k)
    (fun k ↦ permMat (ciptBlockPerm F K
      (fun _ ↦ permOnFinsetCard hI (π₀ m))
      (fun _ ↦ permOnFinsetCard hJ (σ₀ m)) k.succ)) y_F

/-- Reduction of `singleBlockCiptPValue` on `G` to Procedure 1 on the restricted $m \times m$
sub-array `(I, J) = chooseMaxBalancedBiclique G`. -/
theorem singleBlockCiptPValue_eq_dyadic {n p K : ℕ} [NeZero K]
    (x : Fin n → Fin n → Fin p → ℝ) (β_D γ : Fin p → ℝ) (b : ℝ)
    (π₀ σ₀ : ∀ m : ℕ, Equiv.Perm (Fin m))
    (V_sel : ∀ (m : ℕ), Matrix (Fin (m ^ 2)) (Fin p) ℝ →
      Equiv.Perm (Fin m) → Equiv.Perm (Fin m) →
      Fin K → Matrix (Fin (m ^ 2)) (Fin (m ^ 2 - 2 * p)) ℝ)
    (G : Set (Fin n × Fin n)) (ω_e ω_ε : RandomEffectsSpace n) :
    let I := (chooseMaxBalancedBiclique G).1
    let J := (chooseMaxBalancedBiclique G).2
    let m := maxBalancedBicliqueSize G
    let hI : #I = m := card_fst_chooseMaxBalancedBiclique G
    let hJ : #J = m := card_snd_chooseMaxBalancedBiclique G
    let X_m := restrictCellArray I J hI hJ x
    singleBlockCiptPValue x β_D γ b π₀ σ₀ V_sel G ω_e ω_ε =
      iptPValue (dyadicTreatmentMat X_m β_D
          (randomEffectsVec m (restrictRandomEffectsSpace I J hI hJ ω_e)))
        (V_sel m X_m (π₀ m) (σ₀ m))
        (fun k ↦ dyadicPermMat (algConstructPerm K (π₀ m) k.succ)
          (algConstructPerm K (σ₀ m) k.succ))
        (dyadicOutcomeVec X_m (dyadicTreatmentMat X_m β_D
          (randomEffectsVec m (restrictRandomEffectsSpace I J hI hJ ω_e)))
          γ (fun _ ↦ b) (randomEffectsVec m (restrictRandomEffectsSpace I J hI hJ ω_ε))) := by
  intro I J m hI hJ X_m
  refine (iptPValue_singleBlock_eq hI hJ x β_D γ b
    (permOnFinsetCard hI (π₀ m)) (permOnFinsetCard hJ (σ₀ m))
    (V_sel m X_m (π₀ m) (σ₀ m)) ω_e ω_ε).trans ?_
  simp only [permOnFinsetCard_conj]
  rfl

/-- Measurability of `singleBlockCiptPValue` on
`Set (Fin n × Fin n) × (RandomEffectsSpace n × RandomEffectsSpace n)` in `(G, ω_e, ω_ε)`. -/
theorem measurable_singleBlock_iptPValue {n p K : ℕ} [NeZero K]
    (x : Fin n → Fin n → Fin p → ℝ) (β_D γ : Fin p → ℝ) (b : ℝ)
    (π₀ σ₀ : ∀ s : ℕ, Equiv.Perm (Fin s))
    (V_sel : ∀ (s : ℕ), Matrix (Fin (s ^ 2)) (Fin p) ℝ →
      Equiv.Perm (Fin s) → Equiv.Perm (Fin s) →
      Fin K → Matrix (Fin (s ^ 2)) (Fin (s ^ 2 - 2 * p)) ℝ) :
    Measurable fun q : Set (Fin n × Fin n) × (RandomEffectsSpace n × RandomEffectsSpace n) ↦
      singleBlockCiptPValue x β_D γ b π₀ σ₀ V_sel q.1 q.2.1 q.2.2 := by
  have : MeasurableSingletonClass (Set (Fin n × Fin n)) :=
    ⟨fun G ↦ measurableSet_set_finProd n {G}⟩
  refine measurable_from_prod_countable_right fun G ↦ ?_
  let I := (chooseMaxBalancedBiclique G).1
  let J := (chooseMaxBalancedBiclique G).2
  let s := maxBalancedBicliqueSize G
  let hI : #I = s := card_fst_chooseMaxBalancedBiclique G
  let hJ : #J = s := card_snd_chooseMaxBalancedBiclique G
  let X_s := restrictCellArray I J hI hJ x
  have hrew : (fun ω : RandomEffectsSpace n × RandomEffectsSpace n ↦
        singleBlockCiptPValue x β_D γ b π₀ σ₀ V_sel G ω.1 ω.2) =
      (fun q : RandomEffectsSpace s × RandomEffectsSpace s ↦
        iptPValue (dyadicTreatmentMat X_s β_D (randomEffectsVec s q.1))
          (V_sel s X_s (π₀ s) (σ₀ s))
          (fun k ↦ dyadicPermMat (algConstructPerm K (π₀ s) k.succ)
            (algConstructPerm K (σ₀ s) k.succ))
          (dyadicOutcomeVec X_s (dyadicTreatmentMat X_s β_D (randomEffectsVec s q.1))
            γ (fun _ ↦ b) (randomEffectsVec s q.2))) ∘
        Prod.map (restrictRandomEffectsSpace I J hI hJ)
          (restrictRandomEffectsSpace I J hI hJ) :=
    funext fun ω ↦ singleBlockCiptPValue_eq_dyadic x β_D γ b π₀ σ₀ V_sel G ω.1 ω.2
  rw [hrew]
  exact (measurable_iptPValue_randomEffects X_s β_D γ b _ _).comp
    ((measurable_restrictRandomEffectsSpace I J hI hJ).prodMap
      (measurable_restrictRandomEffectsSpace I J hI hJ))

/-! ### 3. Theorem 5: Power of Procedure 2 Under MCAR Missing Data -/

/-- Monotonicity of $s \mapsto s^{-\alpha}$ for $\alpha \ge 0$ and $0 < s_1 \le s_2$. -/
private lemma rpow_neg_le_of_le {s₁ s₂ : ℕ} {α : ℝ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂)
    (hα : 0 ≤ α) : (s₂ : ℝ) ^ (-α) ≤ (s₁ : ℝ) ^ (-α) := by
  have hs₁_r : (0 : ℝ) < (s₁ : ℝ) := Nat.cast_pos.mpr hs₁
  have hs_r : (s₁ : ℝ) ≤ (s₂ : ℝ) := Nat.cast_le.mpr hs
  simpa only [Real.rpow_neg hs₁_r.le, Real.rpow_neg (hs₁_r.le.trans hs_r)] using
    inv_anti₀ (Real.rpow_pos_of_pos hs₁_r α) (Real.rpow_le_rpow hs₁_r.le hs_r hα)

/-- Extract probability-measure instances for all six random-effect laws from
`IsRandomEffectsErrorModel`. -/
private lemma isProbabilityMeasure_of_isRandomEffectsErrorModel
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ}
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe) :
    IsProbabilityMeasure μ_η ∧ IsProbabilityMeasure μ_ξ ∧ IsProbabilityMeasure μ_ζ ∧
      IsProbabilityMeasure μ_ηe ∧ IsProbabilityMeasure μ_ξe ∧ IsProbabilityMeasure μ_ζe := by
  rcases (isRandomEffectsErrorModel_iff μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe).mp hMod with
    ⟨hη, hξ, hζ, hηe, hξe, hζe⟩
  exact ⟨hη.isProbabilityMeasure, hξ.isProbabilityMeasure, hζ.isProbabilityMeasure,
    hηe.isProbabilityMeasure, hξe.isProbabilityMeasure, hζe.isProbabilityMeasure⟩

/-- Conditioning identity reducing single-block Procedure 2 under `setBer(Set.univ, ρ)` and
`randomEffectsMeasure` to uniform bounds over `s₁ ≥ s` via `measureReal_prod_le_of_section_le`. -/
private lemma missingPower_singleBlock_prob_le {n s p K : ℕ} [NeZero K]
    (ρ : unitInterval) (μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ)
    [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ] [IsProbabilityMeasure μ_ζ]
    [IsProbabilityMeasure μ_ηe] [IsProbabilityMeasure μ_ξe] [IsProbabilityMeasure μ_ζe]
    (x : Fin n → Fin n → Fin p → ℝ) (β_D γ : Fin p → ℝ) (b : ℝ)
    (π₀ σ₀ : ∀ m : ℕ, Equiv.Perm (Fin m))
    (V_sel : ∀ (m : ℕ), Matrix (Fin (m ^ 2)) (Fin p) ℝ →
      Equiv.Perm (Fin m) → Equiv.Perm (Fin m) →
      Fin K → Matrix (Fin (m ^ 2)) (Fin (m ^ 2 - 2 * p)) ℝ)
    {ε_prob : ℝ} (hε_nonneg : 0 ≤ ε_prob)
    (h_unif : ∀ (m : ℕ), s ≤ m → ∀ (X_m : Matrix (Fin (m ^ 2)) (Fin p) ℝ)
      (π_m σ_m : Equiv.Perm (Fin m)),
      ((randomEffectsMeasure (n := m) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := m) μ_η μ_ξ μ_ζ)).real
        {q | 1 / ((K + 1 : ℕ) : ℝ) <
          iptPValue (dyadicTreatmentMat X_m β_D (randomEffectsVec m q.1))
            (V_sel m X_m π_m σ_m)
            (fun k ↦ dyadicPermMat (algConstructPerm K π_m k.succ)
              (algConstructPerm K σ_m k.succ))
            (dyadicOutcomeVec X_m (dyadicTreatmentMat X_m β_D (randomEffectsVec m q.1)) γ
              (fun _ ↦ b) (randomEffectsVec m q.2))} ≤ ε_prob) :
    ((setBer((Set.univ : Set (Fin n × Fin n)), ρ)).prod
      ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ))).real
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        singleBlockCiptPValue x β_D γ b π₀ σ₀ V_sel q.1 q.2.1 q.2.2} ≤
      ε_prob + (setBer((Set.univ : Set (Fin n × Fin n)), ρ)).real
        {G | maxBalancedBicliqueSize G < s} := by
  let μ₁ := setBer((Set.univ : Set (Fin n × Fin n)), ρ)
  let μ₂ := (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
    (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)
  let E : Set (Set (Fin n × Fin n)) := {G | s ≤ maxBalancedBicliqueSize G}
  let B : Set (Set (Fin n × Fin n) × (RandomEffectsSpace n × RandomEffectsSpace n)) :=
    {q | 1 / ((K + 1 : ℕ) : ℝ) <
      singleBlockCiptPValue x β_D γ b π₀ σ₀ V_sel q.1 q.2.1 q.2.2}
  have hE : MeasurableSet E := measurableSet_le measurable_const measurable_maxBalancedBicliqueSize
  have hEc : Eᶜ = {G | maxBalancedBicliqueSize G < s} := by ext G; simp [E]
  have hA : MeasurableSet B :=
    measurableSet_lt measurable_const (measurable_singleBlock_iptPValue x β_D γ b π₀ σ₀ V_sel)
  have hsec : ∀ G ∈ E, μ₂.real (Prod.mk G ⁻¹' B) ≤ ε_prob := fun G hG ↦ by
    let I := (chooseMaxBalancedBiclique G).1
    let J := (chooseMaxBalancedBiclique G).2
    let m := maxBalancedBicliqueSize G
    let hI : #I = m := card_fst_chooseMaxBalancedBiclique G
    let hJ : #J = m := card_snd_chooseMaxBalancedBiclique G
    let X_m := restrictCellArray I J hI hJ x
    let φ : RandomEffectsSpace n × RandomEffectsSpace n →
        RandomEffectsSpace m × RandomEffectsSpace m :=
      Prod.map (restrictRandomEffectsSpace I J hI hJ) (restrictRandomEffectsSpace I J hI hJ)
    have hmp : MeasurePreserving φ μ₂
        ((randomEffectsMeasure (n := m) μ_ηe μ_ξe μ_ζe).prod
          (randomEffectsMeasure (n := m) μ_η μ_ξ μ_ζ)) :=
      (measurePreserving_restrictRandomEffectsSpace I J hI hJ μ_ηe μ_ξe μ_ζe).prod
        (measurePreserving_restrictRandomEffectsSpace I J hI hJ μ_η μ_ξ μ_ζ)
    let S : Set (RandomEffectsSpace m × RandomEffectsSpace m) :=
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        iptPValue (dyadicTreatmentMat X_m β_D (randomEffectsVec m q.1))
          (V_sel m X_m (π₀ m) (σ₀ m))
          (fun k ↦ dyadicPermMat (algConstructPerm K (π₀ m) k.succ)
            (algConstructPerm K (σ₀ m) k.succ))
          (dyadicOutcomeVec X_m (dyadicTreatmentMat X_m β_D (randomEffectsVec m q.1)) γ
            (fun _ ↦ b) (randomEffectsVec m q.2))}
    have hS : MeasurableSet S :=
      measurableSet_lt measurable_const (measurable_iptPValue_randomEffects X_m β_D γ b _ _)
    have hpre : Prod.mk G ⁻¹' B = φ ⁻¹' S := by
      ext ω
      change 1 / ((K + 1 : ℕ) : ℝ) <
        singleBlockCiptPValue x β_D γ b π₀ σ₀ V_sel G ω.1 ω.2 ↔ _
      rw [singleBlockCiptPValue_eq_dyadic x β_D γ b π₀ σ₀ V_sel G ω.1 ω.2]
      rfl
    rw [hpre, measureReal_def, hmp.measure_preimage hS.nullMeasurableSet, ← measureReal_def]
    exact h_unif m hG X_m (π₀ m) (σ₀ m)
  have hprod := measureReal_prod_le_of_section_le μ₁ μ₂ hA hE hε_nonneg hsec
  rwa [hEc] at hprod

private lemma tendsto_biclique_lt_prop1_zero (ρ : ℕ → unitInterval)
    (hρ : ∀ n, 0 < (ρ n : ℝ) ∧ (ρ n : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ (setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).real
      {G | maxBalancedBicliqueSize G < prop1BicliqueSize n (ρ n : ℝ)}) atTop (𝓝 0) := by
  have hgood := prop1_maxBalancedBicliqueSize_whp ρ hρ
  have hcomp : ∀ n : ℕ, (setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).real
      {G | maxBalancedBicliqueSize G < prop1BicliqueSize n (ρ n : ℝ)} =
      1 - (setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).real
        {G | prop1BicliqueSize n (ρ n : ℝ) ≤ maxBalancedBicliqueSize G} := fun n ↦ by
    have hm : MeasurableSet {G : Set (Fin n × Fin n) |
        prop1BicliqueSize n (ρ n : ℝ) ≤ maxBalancedBicliqueSize G} :=
      measurableSet_le measurable_const measurable_maxBalancedBicliqueSize
    have hset : {G : Set (Fin n × Fin n) |
        maxBalancedBicliqueSize G < prop1BicliqueSize n (ρ n : ℝ)} =
        {G : Set (Fin n × Fin n) |
          prop1BicliqueSize n (ρ n : ℝ) ≤ maxBalancedBicliqueSize G}ᶜ := by
      ext G; simp
    rw [hset, probReal_compl_eq_one_sub hm]
  simp_rw [hcomp]
  simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hgood

private lemma tendsto_cond_singleBlock_zero_of_prod {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ}
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe) (ρ : ℕ → unitInterval)
    {p : ℕ → ℕ} (x : ∀ n : ℕ, Fin n → Fin n → Fin (p n) → ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ) (b : ℕ → ℝ)
    (π₀ σ₀ : ∀ m : ℕ, Equiv.Perm (Fin m))
    (V_sel : ∀ (n m : ℕ), Matrix (Fin (m ^ 2)) (Fin (p n)) ℝ →
      Equiv.Perm (Fin m) → Equiv.Perm (Fin m) →
      Fin K → Matrix (Fin (m ^ 2)) (Fin (m ^ 2 - 2 * p n)) ℝ)
    (hprod_joint : Tendsto (fun n : ℕ ↦ ((setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).prod
      ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ))).real
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        singleBlockCiptPValue (x n) (β_D n) (γ n) (b n) π₀ σ₀ (V_sel n)
          q.1 q.2.1 q.2.2}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
      {ω_e | δ ≤ ((setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).prod
          (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
        {q | 1 / ((K + 1 : ℕ) : ℝ) <
          singleBlockCiptPValue (x n) (β_D n) (γ n) (b n) π₀ σ₀ (V_sel n)
            q.1 ω_e q.2}}) atTop (𝓝 0) := by
  obtain ⟨hη, hξ, hζ, hηe, hξe, hζe⟩ := isProbabilityMeasure_of_isRandomEffectsErrorModel hMod
  let assoc : ∀ n : ℕ, RandomEffectsSpace n ×
      (Set (Fin n × Fin n) × RandomEffectsSpace n) ≃ᵐ
      Set (Fin n × Fin n) × (RandomEffectsSpace n × RandomEffectsSpace n) := fun n ↦
    { toFun := fun ⟨ω_e, G, ω_ε⟩ ↦ (G, ω_e, ω_ε)
      invFun := fun ⟨G, ω_e, ω_ε⟩ ↦ (ω_e, G, ω_ε)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl
      measurable_toFun := measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
      measurable_invFun := measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd) }
  have hmp : ∀ n : ℕ, MeasurePreserving (assoc n)
      ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
        ((setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).prod
          (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)))
      ((setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).prod
        ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
          (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ))) := fun n ↦ by
    have hprod1 := (measurePreserving_prodAssoc
      (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe)
      (setBer((Set.univ : Set (Fin n × Fin n)), ρ n))
      (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).symm
    have hprod2 := (Measure.measurePreserving_swap
      (μ := randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe)
      (ν := setBer((Set.univ : Set (Fin n × Fin n)), ρ n))).prod
      (MeasurePreserving.id (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ))
    have hprod3 := measurePreserving_prodAssoc
      (setBer((Set.univ : Set (Fin n × Fin n)), ρ n))
      (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe)
      (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)
    have heq : (assoc n : _ → _) =
        ⇑MeasurableEquiv.prodAssoc ∘
          Prod.map Prod.swap id ∘ ⇑MeasurableEquiv.prodAssoc.symm := rfl
    rw [heq]
    exact hprod3.comp (hprod2.comp hprod1)
  let S_n : ∀ n : ℕ, Set (Set (Fin n × Fin n) ×
      (RandomEffectsSpace n × RandomEffectsSpace n)) := fun n ↦
    {q | 1 / ((K + 1 : ℕ) : ℝ) <
      singleBlockCiptPValue (x n) (β_D n) (γ n) (b n) π₀ σ₀ (V_sel n) q.1 q.2.1 q.2.2}
  let A : ∀ n : ℕ, Set (RandomEffectsSpace n ×
      (Set (Fin n × Fin n) × RandomEffectsSpace n)) := fun n ↦ (assoc n) ⁻¹' S_n n
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    (measurableSet_lt measurable_const
      (measurable_singleBlock_iptPValue (x n) (β_D n) (γ n) (b n) π₀ σ₀ (V_sel n))).preimage
      (assoc n).measurable
  have hprod : Tendsto (fun n : ℕ ↦ ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
      ((setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).prod
        (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ))).real (A n)) atTop (𝓝 0) := by
    have h_eq : ∀ n : ℕ, ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
        ((setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).prod
          (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ))).real (A n) =
        ((setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).prod
          ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
            (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ))).real (S_n n) := fun n ↦ by
      have hmS : MeasurableSet (S_n n) := measurableSet_lt measurable_const
        (measurable_singleBlock_iptPValue (x n) (β_D n) (γ n) (b n) π₀ σ₀ (V_sel n))
      rw [measureReal_def, (hmp n).measure_preimage hmS.nullMeasurableSet, ← measureReal_def]
    simpa only [h_eq] using hprod_joint
  simpa only [A, S_n, Set.preimage_preimage, assoc, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    Set.preimage_ofPred_eq] using
    tendsto_cond_prob_zero_of_prod_prob_zero
      (fun n ↦ randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe)
      (fun n ↦ (setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).prod
        (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ))
      hA_meas hprod hδ

private lemma tendsto_biclique_lt_max_prop1_zero (ρ : ℕ → unitInterval)
    (hρ : ∀ n, 0 < (ρ n : ℝ) ∧ (ρ n : ℝ) < 1)
    (hs1 : ∀ᶠ n in atTop, 1 ≤ prop1BicliqueSize n (ρ n : ℝ)) (M : ℕ) :
    Tendsto (fun n : ℕ ↦ (setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).real
      {G | maxBalancedBicliqueSize G < max M (prop1BicliqueSize n (ρ n : ℝ))}) atTop (𝓝 0) := by
  have hM0 : Tendsto (fun n : ℕ ↦ (setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).real
      {G | maxBalancedBicliqueSize G < M}) atTop (𝓝 0) := by
    have h1 := tendsto_maxBalancedBicliqueSize_ge_const_one ρ hρ hs1 M
    have hcomp : ∀ n : ℕ, (setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).real
        {G | maxBalancedBicliqueSize G < M} =
        1 - (setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).real
          {G | M ≤ maxBalancedBicliqueSize G} := fun n ↦ by
      have hm : MeasurableSet {G : Set (Fin n × Fin n) | M ≤ maxBalancedBicliqueSize G} :=
        measurableSet_le measurable_const measurable_maxBalancedBicliqueSize
      have hset : {G : Set (Fin n × Fin n) | maxBalancedBicliqueSize G < M} =
          {G : Set (Fin n × Fin n) | M ≤ maxBalancedBicliqueSize G}ᶜ := by ext G; simp
      rw [hset, probReal_compl_eq_one_sub hm]
    simp_rw [hcomp]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hs0 := tendsto_biclique_lt_prop1_zero ρ hρ
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by simpa using hM0.add hs0)
  have hsub : {G : Set (Fin n × Fin n) |
      maxBalancedBicliqueSize G < max M (prop1BicliqueSize n (ρ n : ℝ))} ⊆
      {G | maxBalancedBicliqueSize G < M} ∪
      {G | maxBalancedBicliqueSize G < prop1BicliqueSize n (ρ n : ℝ)} := by
    intro G hG; exact lt_max_iff.mp (Set.mem_ofPred_eq.mp hG)
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Theorem 5 ($t \in [0, 1)$): under `IsRandomEffectsErrorModel`,
`IsErrorMomentAssumption`, MCAR missingness `setBer(Set.univ, ρ n)` with biclique lower-bound
`s n = prop1BicliqueSize n (ρ n : ℝ)`, `s n > (max (2 / κ) 2 + m_gap) * p n`,
and $|\beta_n| = \Omega(s_n^{-t / (1 + t)})$, the type-II error of single-block Procedure 2 on the
largest balanced biclique converges to $0$ in joint probability over `(G, ω_e, ω_ε)`. -/
theorem thm5_power_miss_lt_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ) (ht1 : t < 1)
    (ρ : ℕ → unitInterval) (hρ : ∀ n, 0 < (ρ n : ℝ) ∧ (ρ n : ℝ) < 1)
    {p : ℕ → ℕ}
    (hp : ∀ᶠ n : ℕ in atTop,
      (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (prop1BicliqueSize n (ρ n : ℝ) : ℝ))
    (x : ∀ n : ℕ, Fin n → Fin n → Fin (p n) → ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ)
    {b : ℕ → ℝ} {c_β : ℝ} (hc_β : 0 < c_β)
    (hb : ∀ᶠ n : ℕ in atTop, c_β * (prop1BicliqueSize n (ρ n : ℝ) : ℝ) ^ (-(t / (1 + t))) ≤ |b n|)
    (π₀ σ₀ : ∀ m : ℕ, Equiv.Perm (Fin m))
    (V_sel : ∀ (n m : ℕ), Matrix (Fin (m ^ 2)) (Fin (p n)) ℝ →
      Equiv.Perm (Fin m) → Equiv.Perm (Fin m) →
      Fin K → Matrix (Fin (m ^ 2)) (Fin (m ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ), prop1BicliqueSize n (ρ n : ℝ) ≤ m →
      ∀ (X_m : Matrix (Fin (m ^ 2)) (Fin (p n)) ℝ) (π_m σ_m : Equiv.Perm (Fin m)),
      ∀ k : Fin K, IsPartiallingOutMatrix X_m
        (dyadicPermMatrix (algConstructPerm K π_m k.succ) (algConstructPerm K σ_m k.succ) X_m)
        (V_sel n m X_m π_m σ_m k)) :
    Tendsto (fun n : ℕ ↦ ((setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).prod
      ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ))).real
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        singleBlockCiptPValue (x n) (β_D n) (γ n) (b n) π₀ σ₀ (V_sel n)
          q.1 q.2.1 q.2.2}) atTop (𝓝 0) := by
  obtain ⟨hη, hξ, hζ, hηe, hξe, hζe⟩ := isProbabilityMeasure_of_isRandomEffectsErrorModel hMod
  have hs1 : ∀ᶠ n in atTop, 1 ≤ prop1BicliqueSize n (ρ n : ℝ) := by
    filter_upwards [hp] with n hpn
    have hcoeff : 0 < max (2 / κ) 2 + m_gap := by linarith [le_max_right (2 / κ) 2]
    have hpos : (0 : ℝ) < (prop1BicliqueSize n (ρ n : ℝ) : ℝ) :=
      lt_of_le_of_lt (mul_nonneg hcoeff.le (Nat.cast_nonneg _)) hpn
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
  rw [Metric.tendsto_nhds]; intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have ht0 : 0 ≤ t := ((isErrorMomentAssumption_iff _ _ _ _ _ _ _ _).mp hMom).1.1
  have ht_nn : 0 ≤ t / (1 + t) := div_nonneg ht0 (by linarith)
  have hev_m := eventually_thm2_typeII_lt_of_lt_one (K := K) hm hc_β hε2 hMod hMom.toFinite ht1
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_m
  filter_upwards [hs1, hp, hb, hV,
    (tendsto_biclique_lt_max_prop1_zero ρ hρ hs1 M₀).eventually (gt_mem_nhds hε2)]
    with n hs1n hpn hbn hVn hGn
  have h_unif : ∀ m : ℕ, max M₀ (prop1BicliqueSize n (ρ n : ℝ)) ≤ m →
      ∀ (X_m : Matrix (Fin (m ^ 2)) (Fin (p n)) ℝ) (π_m σ_m : Equiv.Perm (Fin m)),
      ((randomEffectsMeasure (n := m) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := m) μ_η μ_ξ μ_ζ)).real
        {q | 1 / ((K + 1 : ℕ) : ℝ) <
          iptPValue (dyadicTreatmentMat X_m (β_D n) (randomEffectsVec m q.1))
            (V_sel n m X_m π_m σ_m)
            (fun k ↦ dyadicPermMat (algConstructPerm K π_m k.succ)
              (algConstructPerm K σ_m k.succ))
            (dyadicOutcomeVec X_m (dyadicTreatmentMat X_m (β_D n) (randomEffectsVec m q.1)) (γ n)
              (fun _ ↦ b n) (randomEffectsVec m q.2))} ≤ ε / 2 := fun m hm_max X_m π_m σ_m ↦ by
    have hm_M₀ : M₀ ≤ m := (le_max_left M₀ _).trans hm_max
    have hm_s : prop1BicliqueSize n (ρ n : ℝ) ≤ m := (le_max_right M₀ _).trans hm_max
    have hpm : (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (m : ℝ) :=
      hpn.trans_le (Nat.cast_le.mpr hm_s)
    have hbm : c_β * (m : ℝ) ^ (-(t / (1 + t))) ≤ |b n| :=
      (mul_le_mul_of_nonneg_left (rpow_neg_le_of_le hs1n hm_s ht_nn) hc_β.le).trans hbn
    exact hM₀ m hm_M₀ (p n) hpm X_m (β_D n) (γ n) hbm π_m σ_m (V_sel n m X_m π_m σ_m)
      (hVn m hm_s X_m π_m σ_m)
  have hle := missingPower_singleBlock_prob_le (s := max M₀ (prop1BicliqueSize n (ρ n : ℝ)))
    (ρ n) μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe (x n) (β_D n) (γ n) (b n) π₀ σ₀ (V_sel n) hε2.le h_unif
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- Theorem 5 ($t = 1$): under `IsRandomEffectsErrorModel`,
`IsErrorMomentAssumption`, MCAR missingness `setBer(Set.univ, ρ n)` with biclique lower-bound
`s n = prop1BicliqueSize n (ρ n : ℝ)`, `s n > (max (2 / κ) 2 + m_gap) * p n`,
and $|\beta_n| = \omega(s_n^{-1 / 2})$, the type-II error of single-block Procedure 2 on the
largest balanced biclique converges to $0$ in joint probability over `(G, ω_e, ω_ε)`. -/
theorem thm5_power_miss_eq_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe 1 κ)
    (ρ : ℕ → unitInterval) (hρ : ∀ n, 0 < (ρ n : ℝ) ∧ (ρ n : ℝ) < 1)
    {p : ℕ → ℕ}
    (hp : ∀ᶠ n : ℕ in atTop,
      (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (prop1BicliqueSize n (ρ n : ℝ) : ℝ))
    (x : ∀ n : ℕ, Fin n → Fin n → Fin (p n) → ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ) {b : ℕ → ℝ}
    (hb : ∀ M₀ > 0, ∀ᶠ n : ℕ in atTop,
      M₀ * (prop1BicliqueSize n (ρ n : ℝ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |b n|)
    (π₀ σ₀ : ∀ m : ℕ, Equiv.Perm (Fin m))
    (V_sel : ∀ (n m : ℕ), Matrix (Fin (m ^ 2)) (Fin (p n)) ℝ →
      Equiv.Perm (Fin m) → Equiv.Perm (Fin m) →
      Fin K → Matrix (Fin (m ^ 2)) (Fin (m ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ), prop1BicliqueSize n (ρ n : ℝ) ≤ m →
      ∀ (X_m : Matrix (Fin (m ^ 2)) (Fin (p n)) ℝ) (π_m σ_m : Equiv.Perm (Fin m)),
      ∀ k : Fin K, IsPartiallingOutMatrix X_m
        (dyadicPermMatrix (algConstructPerm K π_m k.succ) (algConstructPerm K σ_m k.succ) X_m)
        (V_sel n m X_m π_m σ_m k)) :
    Tendsto (fun n : ℕ ↦ ((setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).prod
      ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ))).real
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        singleBlockCiptPValue (x n) (β_D n) (γ n) (b n) π₀ σ₀ (V_sel n)
          q.1 q.2.1 q.2.2}) atTop (𝓝 0) := by
  obtain ⟨hη, hξ, hζ, hηe, hξe, hζe⟩ := isProbabilityMeasure_of_isRandomEffectsErrorModel hMod
  have hs1 : ∀ᶠ n in atTop, 1 ≤ prop1BicliqueSize n (ρ n : ℝ) := by
    filter_upwards [hp] with n hpn
    have hcoeff : 0 < max (2 / κ) 2 + m_gap := by linarith [le_max_right (2 / κ) 2]
    have hpos : (0 : ℝ) < (prop1BicliqueSize n (ρ n : ℝ) : ℝ) :=
      lt_of_le_of_lt (mul_nonneg hcoeff.le (Nat.cast_nonneg _)) hpn
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
  rw [Metric.tendsto_nhds]; intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨M_β, hM_β, hev_m⟩ :=
    eventually_thm2_typeII_lt_of_eq_one (K := K) hm hε2 hMod hMom.toFinite
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_m
  filter_upwards [hs1, hp, hb M_β hM_β, hV,
    (tendsto_biclique_lt_max_prop1_zero ρ hρ hs1 M₀).eventually (gt_mem_nhds hε2)]
    with n hs1n hpn hbn hVn hGn
  have h_unif : ∀ m : ℕ, max M₀ (prop1BicliqueSize n (ρ n : ℝ)) ≤ m →
      ∀ (X_m : Matrix (Fin (m ^ 2)) (Fin (p n)) ℝ) (π_m σ_m : Equiv.Perm (Fin m)),
      ((randomEffectsMeasure (n := m) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := m) μ_η μ_ξ μ_ζ)).real
        {q | 1 / ((K + 1 : ℕ) : ℝ) <
          iptPValue (dyadicTreatmentMat X_m (β_D n) (randomEffectsVec m q.1))
            (V_sel n m X_m π_m σ_m)
            (fun k ↦ dyadicPermMat (algConstructPerm K π_m k.succ)
              (algConstructPerm K σ_m k.succ))
            (dyadicOutcomeVec X_m (dyadicTreatmentMat X_m (β_D n) (randomEffectsVec m q.1)) (γ n)
              (fun _ ↦ b n) (randomEffectsVec m q.2))} ≤ ε / 2 := fun m hm_max X_m π_m σ_m ↦ by
    have hm_M₀ : M₀ ≤ m := (le_max_left M₀ _).trans hm_max
    have hm_s : prop1BicliqueSize n (ρ n : ℝ) ≤ m := (le_max_right M₀ _).trans hm_max
    have hpm : (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (m : ℝ) :=
      hpn.trans_le (Nat.cast_le.mpr hm_s)
    have hbm : M_β * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |b n| :=
      (mul_le_mul_of_nonneg_left
        (rpow_neg_le_of_le hs1n hm_s (by norm_num : (0 : ℝ) ≤ 1 / 2)) hM_β.le).trans hbn
    exact hM₀ m hm_M₀ (p n) hpm X_m (β_D n) (γ n) hbm π_m σ_m (V_sel n m X_m π_m σ_m)
      (hVn m hm_s X_m π_m σ_m)
  have hle := missingPower_singleBlock_prob_le (s := max M₀ (prop1BicliqueSize n (ρ n : ℝ)))
    (ρ n) μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe (x n) (β_D n) (γ n) (b n) π₀ σ₀ (V_sel n) hε2.le h_unif
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- Conditional-in-probability form of Theorem 5 ($t \in [0, 1)$): given
$(\mathbf{X}, \mathbf{D})$, $\mathbb{P}(\mathrm{pval} > \frac{1}{K+1} \mid \mathbf{X}, \mathbf{D})
\to_p 0$ as $n \to \infty$, matching lines 932 and 1619–1629 of `arxiv_v2.tex`. -/
theorem thm5_power_miss_cond_lt_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ) (ht1 : t < 1)
    (ρ : ℕ → unitInterval) (hρ : ∀ n, 0 < (ρ n : ℝ) ∧ (ρ n : ℝ) < 1)
    {p : ℕ → ℕ}
    (hp : ∀ᶠ n : ℕ in atTop,
      (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (prop1BicliqueSize n (ρ n : ℝ) : ℝ))
    (x : ∀ n : ℕ, Fin n → Fin n → Fin (p n) → ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ)
    {b : ℕ → ℝ} {c_β : ℝ} (hc_β : 0 < c_β)
    (hb : ∀ᶠ n : ℕ in atTop, c_β * (prop1BicliqueSize n (ρ n : ℝ) : ℝ) ^ (-(t / (1 + t))) ≤ |b n|)
    (π₀ σ₀ : ∀ m : ℕ, Equiv.Perm (Fin m))
    (V_sel : ∀ (n m : ℕ), Matrix (Fin (m ^ 2)) (Fin (p n)) ℝ →
      Equiv.Perm (Fin m) → Equiv.Perm (Fin m) →
      Fin K → Matrix (Fin (m ^ 2)) (Fin (m ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ), prop1BicliqueSize n (ρ n : ℝ) ≤ m →
      ∀ (X_m : Matrix (Fin (m ^ 2)) (Fin (p n)) ℝ) (π_m σ_m : Equiv.Perm (Fin m)),
      ∀ k : Fin K, IsPartiallingOutMatrix X_m
        (dyadicPermMatrix (algConstructPerm K π_m k.succ) (algConstructPerm K σ_m k.succ) X_m)
        (V_sel n m X_m π_m σ_m k))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
      {ω_e | δ ≤ ((setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).prod
          (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
        {q | 1 / ((K + 1 : ℕ) : ℝ) <
          singleBlockCiptPValue (x n) (β_D n) (γ n) (b n) π₀ σ₀ (V_sel n)
            q.1 ω_e q.2}}) atTop (𝓝 0) :=
  tendsto_cond_singleBlock_zero_of_prod hMod ρ x β_D γ b π₀ σ₀ V_sel
    (thm5_power_miss_lt_one hm hMod hMom ht1 ρ hρ hp x β_D γ hc_β hb π₀ σ₀ V_sel hV) hδ

/-- Conditional-in-probability form of Theorem 5 ($t = 1$): given
$(\mathbf{X}, \mathbf{D})$, $\mathbb{P}(\mathrm{pval} > \frac{1}{K+1} \mid \mathbf{X}, \mathbf{D})
\to_p 0$ as $n \to \infty$. -/
theorem thm5_power_miss_cond_eq_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe 1 κ)
    (ρ : ℕ → unitInterval) (hρ : ∀ n, 0 < (ρ n : ℝ) ∧ (ρ n : ℝ) < 1)
    {p : ℕ → ℕ}
    (hp : ∀ᶠ n : ℕ in atTop,
      (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (prop1BicliqueSize n (ρ n : ℝ) : ℝ))
    (x : ∀ n : ℕ, Fin n → Fin n → Fin (p n) → ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ) {b : ℕ → ℝ}
    (hb : ∀ M₀ > 0, ∀ᶠ n : ℕ in atTop,
      M₀ * (prop1BicliqueSize n (ρ n : ℝ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |b n|)
    (π₀ σ₀ : ∀ m : ℕ, Equiv.Perm (Fin m))
    (V_sel : ∀ (n m : ℕ), Matrix (Fin (m ^ 2)) (Fin (p n)) ℝ →
      Equiv.Perm (Fin m) → Equiv.Perm (Fin m) →
      Fin K → Matrix (Fin (m ^ 2)) (Fin (m ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ), prop1BicliqueSize n (ρ n : ℝ) ≤ m →
      ∀ (X_m : Matrix (Fin (m ^ 2)) (Fin (p n)) ℝ) (π_m σ_m : Equiv.Perm (Fin m)),
      ∀ k : Fin K, IsPartiallingOutMatrix X_m
        (dyadicPermMatrix (algConstructPerm K π_m k.succ) (algConstructPerm K σ_m k.succ) X_m)
        (V_sel n m X_m π_m σ_m k))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
      {ω_e | δ ≤ ((setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).prod
          (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
        {q | 1 / ((K + 1 : ℕ) : ℝ) <
          singleBlockCiptPValue (x n) (β_D n) (γ n) (b n) π₀ σ₀ (V_sel n)
            q.1 ω_e q.2}}) atTop (𝓝 0) :=
  tendsto_cond_singleBlock_zero_of_prod hMod ρ x β_D γ b π₀ σ₀ V_sel
    (thm5_power_miss_eq_one hm hMod hMom ρ hρ hp x β_D γ hb π₀ σ₀ V_sel hV) hδ

/-- Scenario (i) (Appendix A.2, lines 941–946): for constant MCAR
observation probability $\rho \in (0, 1)$, `prop1BicliqueSize n ρ` diverges logarithmically to
$\infty$. -/
theorem tendsto_prop1BicliqueSize_const_atTop {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Tendsto (fun n : ℕ ↦ prop1BicliqueSize n ρ) atTop atTop := by
  have hodds_pos : 0 < obsOdds ρ := obsOdds_pos h0 h1
  have hlog : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) * obsOdds ρ * Real.log (n : ℝ)) atTop atTop :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity : 0 < (1 / 3 : ℝ) * obsOdds ρ))
  have hrate : Tendsto (fun n : ℕ ↦ prop1BicliqueRate n ρ) atTop atTop :=
    hlog.congr' ((prop1BicliqueRate_const_eventually h0 h1).mono fun _ h ↦ h.symm)
  simp_rw [prop1BicliqueSize_def]
  exact tendsto_nat_floor_atTop.comp hrate

/-- Theorem 5 specialization to constant missingness probability $\rho \in (0, 1)$ (Scenario (i))
with $t \in [0, 1)$ and $|\beta_n| = \Omega((\log n)^{-t / (1 + t)})$. -/
theorem thm5_power_miss_const_lt_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ) (ht1 : t < 1)
    (ρ : unitInterval) (hρ : 0 < (ρ : ℝ) ∧ (ρ : ℝ) < 1)
    {p : ℕ → ℕ}
    (hp : ∀ᶠ n : ℕ in atTop,
      (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (prop1BicliqueSize n (ρ : ℝ) : ℝ))
    (x : ∀ n : ℕ, Fin n → Fin n → Fin (p n) → ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ)
    {b : ℕ → ℝ} {c_β : ℝ} (hc_β : 0 < c_β)
    (hb : ∀ᶠ n : ℕ in atTop, c_β * (prop1BicliqueSize n (ρ : ℝ) : ℝ) ^ (-(t / (1 + t))) ≤ |b n|)
    (π₀ σ₀ : ∀ m : ℕ, Equiv.Perm (Fin m))
    (V_sel : ∀ (n m : ℕ), Matrix (Fin (m ^ 2)) (Fin (p n)) ℝ →
      Equiv.Perm (Fin m) → Equiv.Perm (Fin m) →
      Fin K → Matrix (Fin (m ^ 2)) (Fin (m ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ), prop1BicliqueSize n (ρ : ℝ) ≤ m →
      ∀ (X_m : Matrix (Fin (m ^ 2)) (Fin (p n)) ℝ) (π_m σ_m : Equiv.Perm (Fin m)),
      ∀ k : Fin K, IsPartiallingOutMatrix X_m
        (dyadicPermMatrix (algConstructPerm K π_m k.succ) (algConstructPerm K σ_m k.succ) X_m)
        (V_sel n m X_m π_m σ_m k)) :
    Tendsto (fun n : ℕ ↦ ((setBer((Set.univ : Set (Fin n × Fin n)), ρ)).prod
      ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ))).real
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        singleBlockCiptPValue (x n) (β_D n) (γ n) (b n) π₀ σ₀ (V_sel n)
          q.1 q.2.1 q.2.2}) atTop (𝓝 0) :=
  thm5_power_miss_lt_one hm hMod hMom ht1 (fun _ ↦ ρ) (fun _ ↦ hρ)
    hp x β_D γ hc_β hb π₀ σ₀ V_sel hV

/-- Theorem 5 specialization to constant missingness probability $\rho \in (0, 1)$ (Scenario (i))
with $t = 1$. -/
theorem thm5_power_miss_const_eq_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe 1 κ)
    (ρ : unitInterval) (hρ : 0 < (ρ : ℝ) ∧ (ρ : ℝ) < 1)
    {p : ℕ → ℕ}
    (hp : ∀ᶠ n : ℕ in atTop,
      (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (prop1BicliqueSize n (ρ : ℝ) : ℝ))
    (x : ∀ n : ℕ, Fin n → Fin n → Fin (p n) → ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ) {b : ℕ → ℝ}
    (hb : ∀ M₀ > 0, ∀ᶠ n : ℕ in atTop,
      M₀ * (prop1BicliqueSize n (ρ : ℝ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |b n|)
    (π₀ σ₀ : ∀ m : ℕ, Equiv.Perm (Fin m))
    (V_sel : ∀ (n m : ℕ), Matrix (Fin (m ^ 2)) (Fin (p n)) ℝ →
      Equiv.Perm (Fin m) → Equiv.Perm (Fin m) →
      Fin K → Matrix (Fin (m ^ 2)) (Fin (m ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ), prop1BicliqueSize n (ρ : ℝ) ≤ m →
      ∀ (X_m : Matrix (Fin (m ^ 2)) (Fin (p n)) ℝ) (π_m σ_m : Equiv.Perm (Fin m)),
      ∀ k : Fin K, IsPartiallingOutMatrix X_m
        (dyadicPermMatrix (algConstructPerm K π_m k.succ) (algConstructPerm K σ_m k.succ) X_m)
        (V_sel n m X_m π_m σ_m k)) :
    Tendsto (fun n : ℕ ↦ ((setBer((Set.univ : Set (Fin n × Fin n)), ρ)).prod
      ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ))).real
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        singleBlockCiptPValue (x n) (β_D n) (γ n) (b n) π₀ σ₀ (V_sel n)
          q.1 q.2.1 q.2.2}) atTop (𝓝 0) :=
  thm5_power_miss_eq_one hm hMod hMom (fun _ ↦ ρ) (fun _ ↦ hρ)
    hp x β_D γ hb π₀ σ₀ V_sel hV

/-! ### 4. Rademacher Non-Vacuity Witness for Theorem 5 -/

/-- Joint non-vacuity witness for Theorem 5 ($\rho = 1 / 2$, $t = 0$,
$p = 1$, $K = 1$, $\kappa = 1 / 2$, $m_{\mathrm{gap}} = 1$, $\beta = 1$): on six i.i.d. Rademacher
random-effects laws and MCAR missingness `setBer(Set.univ, 1/2)`, all hypotheses hold jointly for
arbitrary design arrays `x n`. -/
theorem nonvacuity_thm5_power_miss_rademacher
    (x : ∀ n : ℕ, Fin n → Fin n → Fin 1 → ℝ) (β_D γ : ℕ → Fin 1 → ℝ) :
    ∃ (V_sel : ∀ (m : ℕ), Matrix (Fin (m ^ 2)) (Fin 1) ℝ →
        Equiv.Perm (Fin m) → Equiv.Perm (Fin m) →
        Fin 1 → Matrix (Fin (m ^ 2)) (Fin (m ^ 2 - 2 * 1)) ℝ),
      (∀ (m : ℕ), 6 ≤ m → ∀ (X_m : Matrix (Fin (m ^ 2)) (Fin 1) ℝ)
        (π_m σ_m : Equiv.Perm (Fin m)) (k : Fin 1),
        IsPartiallingOutMatrix X_m
          (dyadicPermMatrix (algConstructPerm 1 π_m k.succ) (algConstructPerm 1 σ_m k.succ) X_m)
          (V_sel m X_m π_m σ_m k)) ∧
      Tendsto (fun n : ℕ ↦
        ((setBer((Set.univ : Set (Fin n × Fin n)), ⟨1 / 2, by norm_num⟩)).prod
          ((randomEffectsMeasure (n := n) rademacherMeasure rademacherMeasure
            rademacherMeasure).prod (randomEffectsMeasure (n := n) rademacherMeasure
              rademacherMeasure rademacherMeasure))).real
        {q | 1 / ((1 + 1 : ℕ) : ℝ) <
          singleBlockCiptPValue (x n) (β_D n) (γ n) 1 (fun _ ↦ 1) (fun _ ↦ 1) V_sel
            q.1 q.2.1 q.2.2})
        atTop (𝓝 0) := by
  let ρ : unitInterval := ⟨1 / 2, by norm_num⟩
  have hρ : 0 < (ρ : ℝ) ∧ (ρ : ℝ) < 1 := by norm_num [ρ]
  have hrank : ∀ m : ℕ, 6 ≤ m → (m ^ 2 - 2 * 1) + 2 * 1 ≤ m ^ 2 := fun m hm ↦
    have h2 : 2 ≤ m ^ 2 := by nlinarith
    (Nat.sub_add_cancel h2).le
  let V_sel : ∀ (m : ℕ), Matrix (Fin (m ^ 2)) (Fin 1) ℝ →
      Equiv.Perm (Fin m) → Equiv.Perm (Fin m) →
      Fin 1 → Matrix (Fin (m ^ 2)) (Fin (m ^ 2 - 2 * 1)) ℝ := fun m X_m π_m σ_m k ↦
    if h : 6 ≤ m then choosePartiallingOutMatrix X_m
      (dyadicPermMatrix (algConstructPerm 1 π_m k.succ) (algConstructPerm 1 σ_m k.succ) X_m)
      (hrank m h) else 0
  have hV_cond : ∀ (m : ℕ), 6 ≤ m → ∀ (X_m : Matrix (Fin (m ^ 2)) (Fin 1) ℝ)
      (π_m σ_m : Equiv.Perm (Fin m)) (k : Fin 1),
      IsPartiallingOutMatrix X_m
        (dyadicPermMatrix (algConstructPerm 1 π_m k.succ) (algConstructPerm 1 σ_m k.succ) X_m)
        (V_sel m X_m π_m σ_m k) := fun m hm X_m π_m σ_m k ↦ by
    dsimp [V_sel]; rw [dite_eq_left hm]
    exact isPartiallingOutMatrix_choosePartiallingOutMatrix _ _ _
  refine ⟨V_sel, hV_cond, ?_⟩
  have hs_top := tendsto_prop1BicliqueSize_const_atTop hρ.1 hρ.2
  have hp : ∀ᶠ n : ℕ in atTop,
      (max (2 / (1 / 2 : ℝ)) 2 + 1) * ((1 : ℕ) : ℝ) < (prop1BicliqueSize n (ρ : ℝ) : ℝ) := by
    filter_upwards [hs_top.eventually (eventually_ge_atTop (6 : ℕ))] with n hn
    have : (6 : ℝ) ≤ (prop1BicliqueSize n (ρ : ℝ) : ℝ) := by exact_mod_cast hn
    norm_num; linarith
  have hb : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) * (prop1BicliqueSize n (ρ : ℝ) : ℝ) ^ (-((0 : ℝ) / (1 + 0))) ≤ |(1 : ℝ)| :=
    Eventually.of_forall fun n ↦ by simp
  have hV : ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ), prop1BicliqueSize n (ρ : ℝ) ≤ m →
      ∀ (X_m : Matrix (Fin (m ^ 2)) (Fin 1) ℝ) (π_m σ_m : Equiv.Perm (Fin m)),
      ∀ k : Fin 1, IsPartiallingOutMatrix X_m
        (dyadicPermMatrix (algConstructPerm 1 π_m k.succ) (algConstructPerm 1 σ_m k.succ) X_m)
        (V_sel m X_m π_m σ_m k) := by
    filter_upwards [hs_top.eventually (eventually_ge_atTop (6 : ℕ))] with n hn m hm X_m π_m σ_m k
    exact hV_cond m (hn.trans hm) X_m π_m σ_m k
  exact thm5_power_miss_const_lt_one (K := 1) (t := 0) (κ := 1 / 2)
    (m_gap := 1) zero_lt_one isRandomEffectsErrorModel_rademacher
    (isErrorMomentAssumption_rademacher ⟨le_rfl, zero_le_one⟩) zero_lt_one ρ hρ hp x β_D γ
    zero_lt_one hb (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ V_sel) hV

end Papers.arxiv_2601_08610

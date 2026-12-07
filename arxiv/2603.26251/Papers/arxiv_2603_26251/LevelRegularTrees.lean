module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yizhe Ji, Xiaopan Lian, Kun
   Yang, "Effect of edge-stretching on Steklov eigenvalues and sharp Steklov eigenvalue bounds
   on leaf--boundary trees", arXiv:2603.26251v1, https://arxiv.org/abs/2603.26251. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26251.LevelRegularFlux

import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Explicit Steklov Spectra and Multiplicities for Level-Regular Trees

This module completes the orthonormal eigenbasis diagonalization and multiplicity formulas for
level-regular trees (Theorem 1.6), transfers them along graph isomorphisms to arbitrary finite
balanced trees, and derives the complete `m`-ary tree spectrum (Corollary 1.7) and non-constant
branching comparison (Example 2.8) in Section 2.3 (`final2.tex:323-341, 510-552`) of
`arXiv:2603.26251v1`.

## Main declarations

- `Papers.arxiv_2603_26251.balancedTree_steklovSpectrum_multiset`,
  `balancedTree_count_steklovEigenvalue_zero`,
  `balancedTree_count_steklovEigenvalue_eq_levelEigenvalue`,
  `balancedTree_steklovEigenvalue_two_of_two_le` (Theorem 1.6 on `balancedTree`).
- `Papers.arxiv_2603_26251.Iso.steklovEigenvalue_map`,
  `isBalancedTree_depthBoundary_steklovSpectrum_multiset`,
  `isBalancedTree_depthBoundary_count_steklovEigenvalue_zero`,
  `isBalancedTree_depthBoundary_count_steklovEigenvalue_eq_levelEigenvalue`,
  `isBalancedTree_steklovSpectrum_multiset`, `isBalancedTree_count_steklovEigenvalue_zero`,
  `isBalancedTree_count_steklovEigenvalue_eq_levelEigenvalue`,
  `isBalancedTree_steklovEigenvalue_two` (Theorem 1.6 on arbitrary balanced trees).
- `Papers.arxiv_2603_26251.levelEigenvalue_const`,
  `completeMaryTree_steklovSpectrum_multiset`, `completeMaryTree_count_steklovEigenvalue`,
  `completeMaryTree_steklovEigenvalue_two` (Corollary 1.7),
  `example_nonconstant_branching` (Example 2.8).

## Source correspondence

- Theorem 1.6 (`final2.tex:323-330, 510-540`): `balancedTree_steklovSpectrum_multiset`,
  `balancedTree_count_steklovEigenvalue_zero`,
  `balancedTree_count_steklovEigenvalue_eq_levelEigenvalue`,
  `balancedTree_steklovEigenvalue_two_of_two_le`,
  `isBalancedTree_depthBoundary_steklovSpectrum_multiset`,
  `isBalancedTree_depthBoundary_count_steklovEigenvalue_zero`,
  `isBalancedTree_depthBoundary_count_steklovEigenvalue_eq_levelEigenvalue`,
  `isBalancedTree_steklovSpectrum_multiset`, `isBalancedTree_count_steklovEigenvalue_zero`,
  `isBalancedTree_count_steklovEigenvalue_eq_levelEigenvalue`,
  `isBalancedTree_steklovEigenvalue_two`.
- Corollary 1.7, Eq. (8) (`final2.tex:332-338, 542-544`): `levelEigenvalue_const`,
  `completeMaryTree_steklovSpectrum_multiset`, `completeMaryTree_count_steklovEigenvalue`,
  `completeMaryTree_steklovEigenvalue_two`.
- Example 2.8 (`final2.tex:546-552`): `example_nonconstant_branching`.

## Formalization Notes

- Stating Theorem 1.6 on `levelRegularBoundary h c` and `depthBoundary T o h` covers all
  `c : Fin h → ℕ+` (including `c 0 = 1`), while `isBalancedTree_*` specializes to `T.leafFinset`
  under `2 ≤ c 0` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2603_26251

open Finset Matrix SimpleGraph

section SpectrumFormula

private noncomputable def zeroSumBasis (m : ℕ+) :
    OrthonormalBasis (Fin ((m : ℕ) - 1)) ℝ
      (ℝ ∙ (WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))))ᗮ :=
  have hne : (WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x ⟨0, m.pos⟩) h
    simp at h0
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = ((m : ℕ) - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace, Fintype.card_fin]; have hm := m.pos; omega⟩
  OrthonormalBasis.fromOrthogonalSpanSingleton ((m : ℕ) - 1) hne

private noncomputable def zeroSumBasisVec (m : ℕ+) (r : Fin ((m : ℕ) - 1)) : Fin m → ℝ :=
  fun p ↦ (zeroSumBasis m r : EuclideanSpace ℝ (Fin m)) p

private lemma sum_zeroSumBasisVec (m : ℕ+) (r : Fin ((m : ℕ) - 1)) :
    ∑ p : Fin m, zeroSumBasisVec m r p = 0 := by
  have hmem := (zeroSumBasis m r).2
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
  simpa [zeroSumBasisVec, PiLp.inner_apply] using hmem

private lemma sum_zeroSumBasisVec_mul (m : ℕ+) (r s : Fin ((m : ℕ) - 1)) :
    ∑ p : Fin m, zeroSumBasisVec m r p * zeroSumBasisVec m s p = if r = s then 1 else 0 := by
  have hor := (orthonormal_iff_ite.mp (zeroSumBasis m).orthonormal) r s
  rw [Submodule.coe_inner, PiLp.inner_apply] at hor
  simpa [zeroSumBasisVec, mul_comm] using hor

private abbrev SpecIdx {h : ℕ} (c : Fin h → ℕ+) : Type :=
  Unit ⊕ Σ d : Fin h, Fin (levelCard h c d.1) × Fin ((c d : ℕ) - 1)

private lemma card_specIdx {h : ℕ} (c : Fin h → ℕ+) :
    Fintype.card (SpecIdx c) = levelCard h c h := by
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  suffices key : ∀ k (hk : k ≤ h),
      1 + ∑ t : Fin k, levelCard h c t.1 * ((c ⟨t.1, by omega⟩ : ℕ) - 1) = levelCard h c k from
    key h le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← add_assoc, ih (Nat.le_of_succ_le hk), levelCard_succ_of_lt hk]
    have hc : 1 ≤ (c ⟨k, hk⟩ : ℕ) := (c ⟨k, hk⟩).pos
    rw [Nat.mul_sub_left_distrib, mul_one,
      ← Nat.add_sub_assoc (Nat.le_mul_of_pos_right _ hc), Nat.add_sub_cancel_left]

private def blockLeafEquiv {h : ℕ} (c : Fin h → ℕ+) (d : Fin h) :
    (Fin (levelCard h c d.1) × Fin (c d : ℕ) × Fin (levelSpanProd c (d.1 + 1) h)) ≃
      ↥(levelRegularBoundary h c) where
  toFun q :=
    ⟨⟨⟨h, Nat.lt_succ_self h⟩,
      ⟨(q.1.1 * (c d : ℕ) + q.2.1.1) * levelSpanProd c (d.1 + 1) h + q.2.2.1, by
        rw [← levelCard_mul_levelSpanProd c (Nat.le_of_lt d.isLt) le_rfl,
          levelSpanProd_eq_mul_succ c d.isLt d.isLt, ← mul_assoc]
        have h1 : q.1.1 * (c d : ℕ) + q.2.1.1 < levelCard h c d.1 * (c d : ℕ) := by
          nlinarith [q.1.isLt, q.2.1.isLt]
        nlinarith [q.2.2.isLt, levelSpanProd_pos c (d.1 + 1) h]⟩⟩, mem_levelRegularBoundary.mpr rfl⟩
  invFun x :=
    let S1 := levelSpanProd c (d.1 + 1) h
    let S0 := levelSpanProd c d.1 h
    (⟨x.1.idx.val / S0, by
        have hx : x.1.idx.val < levelCard h c d.1 * S0 := by
          rw [levelCard_mul_levelSpanProd c (Nat.le_of_lt d.isLt) le_rfl]
          exact x.1.idx.isLt.trans_eq (congrArg (levelCard h c) (mem_levelRegularBoundary.mp x.2))
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
     ⟨(x.1.idx.val / S1) % (c d : ℕ), Nat.mod_lt _ (c d).pos⟩,
     ⟨x.1.idx.val % S1, Nat.mod_lt _ (levelSpanProd_pos c (d.1 + 1) h)⟩)
  left_inv q := by
    rcases q with ⟨v, p, q⟩
    have hS1 : 0 < levelSpanProd c (d.1 + 1) h := levelSpanProd_pos c (d.1 + 1) h
    have hdiv1 : ((v.1 * (c d : ℕ) + p.1) * levelSpanProd c (d.1 + 1) h + q.1) /
        levelSpanProd c (d.1 + 1) h = v.1 * (c d : ℕ) + p.1 := by
      rw [mul_comm _ (levelSpanProd c (d.1 + 1) h), Nat.mul_add_div hS1,
        Nat.div_eq_of_lt q.isLt, add_zero]
    have hdiv0 : ((v.1 * (c d : ℕ) + p.1) * levelSpanProd c (d.1 + 1) h + q.1) /
        levelSpanProd c d.1 h = v.1 := by
      rw [levelSpanProd_eq_mul_succ c d.isLt d.isLt, mul_comm (c d : ℕ),
        ← Nat.div_div_eq_div_mul, hdiv1, mul_comm, Nat.mul_add_div (c d).pos,
        Nat.div_eq_of_lt p.isLt, add_zero]
    refine Prod.ext (Fin.ext hdiv0) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · dsimp only; rw [hdiv1, add_comm _ p.1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.isLt]
    · dsimp only; rw [add_comm _ q.1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
  right_inv x := by
    refine Subtype.ext (BalancedTreeVertex.ext_iff_val.mpr
      ⟨Fin.ext (mem_levelRegularBoundary.mp x.2).symm, ?_⟩)
    dsimp only
    rw [levelSpanProd_eq_mul_succ c d.isLt d.isLt, mul_comm (c d : ℕ),
      ← Nat.div_div_eq_div_mul, mul_comm (_ / _ / _), Nat.div_add_mod,
      mul_comm (_ / _), Nat.div_add_mod]

private lemma levelEigenfunction_blockLeafEquiv {h : ℕ} (c : Fin h → ℕ+) (d : Fin h)
    (vIdx : Fin (levelCard h c d.1)) (α : Fin (c d) → ℝ) (v : Fin (levelCard h c d.1))
    (p : Fin (c d : ℕ)) (q : Fin (levelSpanProd c (d.1 + 1) h)) :
    levelEigenfunction c d vIdx α (blockLeafEquiv c d (v, p, q)).1 =
      if v = vIdx then α p else 0 := by
  let x := blockLeafEquiv c d (v, p, q)
  have hx_lvl : x.1.level.val = h := mem_levelRegularBoundary.mp x.2
  have hdiv0 : x.1.idx.val / levelSpanProd c d.1 x.1.level.val = v.1 := by
    rw [show levelSpanProd c d.1 x.1.level.val = levelSpanProd c d.1 h by rw [hx_lvl]]
    exact congrArg Fin.val (congrArg Prod.fst ((blockLeafEquiv c d).left_inv (v, p, q)))
  have hmod1 : (x.1.idx.val / levelSpanProd c (d.1 + 1) x.1.level.val) % (c d : ℕ) = p.1 := by
    rw [show levelSpanProd c (d.1 + 1) x.1.level.val = levelSpanProd c (d.1 + 1) h by rw [hx_lvl]]
    exact congrArg Fin.val (congrArg (Prod.fst ∘ Prod.snd)
      ((blockLeafEquiv c d).left_inv (v, p, q)))
  change levelEigenfunction c d vIdx α x.1 = _
  rw [levelEigenfunction_def]
  by_cases hv : v = vIdx
  · rw [dite_eq_left ⟨by omega, hdiv0.trans (congrArg Fin.val hv)⟩, ite_eq_left hv]
    have hr : radialFluxSeq (branchSubVec c d) (x.1.level.val - d.1) = 1 := by
      rw [hx_lvl, show h - d.1 = (h - 1 - d.1) + 1 by omega, radialFluxSeq_succ_self]
    rw [show (⟨_, Nat.mod_lt _ (c d).pos⟩ : Fin (c d)) = p from Fin.ext hmod1, hr, mul_one]
  · rw [dite_eq_right (fun hlt ↦ hv (Fin.ext (hdiv0.symm.trans hlt.2))), ite_eq_right hv]

private lemma sum_levelEigenfunction_mul {h : ℕ} (c : Fin h → ℕ+) (d : Fin h)
    (vIdx : Fin (levelCard h c d.1)) (α : Fin (c d) → ℝ)
    (g : ↥(levelRegularBoundary h c) → ℝ) :
    ∑ x : ↥(levelRegularBoundary h c), levelEigenfunction c d vIdx α x.1 * g x =
      ∑ p : Fin (c d), α p *
        ∑ q : Fin (levelSpanProd c (d.1 + 1) h), g (blockLeafEquiv c d (vIdx, p, q)) := by
  rw [← Equiv.sum_comp (blockLeafEquiv c d)]
  simp only [Fintype.sum_prod_type, levelEigenfunction_blockLeafEquiv]
  rw [Finset.sum_eq_single vIdx]
  · exact Finset.sum_congr rfl fun p _ ↦ by rw [ite_eq_left rfl, Finset.mul_sum]
  · intro v _ hv; simp [ite_eq_right hv]
  · intro hmem; exact (hmem (Finset.mem_univ vIdx)).elim

private lemma levelEigenfunction_blockLeafEquiv_of_lt {h : ℕ} (c : Fin h → ℕ+)
    {d₁ d₂ : Fin h} (hd : d₁.1 < d₂.1) (v₁ : Fin (levelCard h c d₁.1))
    (α₁ : Fin (c d₁) → ℝ) (v₂ : Fin (levelCard h c d₂.1)) :
    ∃ C : ℝ, ∀ (p : Fin (c d₂ : ℕ)) (q : Fin (levelSpanProd c (d₂.1 + 1) h)),
      levelEigenfunction c d₁ v₁ α₁ (blockLeafEquiv c d₂ (v₂, p, q)).1 = C := by
  let k0 := v₂.1 / levelSpanProd c d₁.1 d₂.1
  let k1 := (v₂.1 / levelSpanProd c (d₁.1 + 1) d₂.1) % (c d₁ : ℕ)
  refine ⟨if k0 = v₁.1 then α₁ ⟨k1, Nat.mod_lt _ (c d₁).pos⟩ *
    radialFluxSeq (branchSubVec c d₁) (h - d₁.1) else 0, fun p q ↦ ?_⟩
  let x := blockLeafEquiv c d₂ (v₂, p, q)
  have hx_lvl : x.1.level.val = h := mem_levelRegularBoundary.mp x.2
  have hdiv2 : x.1.idx.val / levelSpanProd c d₂.1 h = v₂.1 :=
    congrArg Fin.val (congrArg Prod.fst ((blockLeafEquiv c d₂).left_inv (v₂, p, q)))
  have hx_div0 : x.1.idx.val / levelSpanProd c d₁.1 x.1.level.val = k0 := by
    rw [show levelSpanProd c d₁.1 x.1.level.val = levelSpanProd c d₂.1 h * levelSpanProd c d₁.1 d₂.1
      by rw [hx_lvl, mul_comm, levelSpanProd_mul_levelSpanProd c hd.le (Nat.le_of_lt d₂.isLt)],
      ← Nat.div_div_eq_div_mul, hdiv2]
  have hx_div1 : (x.1.idx.val / levelSpanProd c (d₁.1 + 1) x.1.level.val) % (c d₁ : ℕ) = k1 := by
    rw [show levelSpanProd c (d₁.1 + 1) x.1.level.val =
        levelSpanProd c d₂.1 h * levelSpanProd c (d₁.1 + 1) d₂.1 by
      rw [hx_lvl, mul_comm, levelSpanProd_mul_levelSpanProd c hd (Nat.le_of_lt d₂.isLt)],
      ← Nat.div_div_eq_div_mul, hdiv2]
  have hsub : x.1.level.val - d₁.1 = h - d₁.1 := by rw [hx_lvl]
  change levelEigenfunction c d₁ v₁ α₁ x.1 = _
  rw [levelEigenfunction_def]
  by_cases hk : k0 = v₁.1
  · rw [dite_eq_left ⟨by omega, hx_div0.trans hk⟩, ite_eq_left hk]
    exact congrArg₂ (· * ·) (congrArg α₁ (Fin.ext hx_div1)) (congrArg _ hsub)
  · rw [dite_eq_right (fun hlt ↦ hk (hx_div0.symm.trans hlt.2)), ite_eq_right hk]

private noncomputable def specBasisVec (h : ℕ) (c : Fin h → ℕ+) :
    SpecIdx c → EuclideanSpace ℝ ↥(levelRegularBoundary h c)
  | .inl () => WithLp.toLp 2 (fun _ ↦ 1 / Real.sqrt (levelCard h c h))
  | .inr ⟨d, vIdx, r⟩ => WithLp.toLp 2 (fun x ↦
      (1 / Real.sqrt (levelSpanProd c (d.1 + 1) h)) *
        levelEigenfunction c d vIdx (zeroSumBasisVec (c d) r) x.1)

private lemma inner_specBasisVec_inl_inr {h : ℕ} (c : Fin h → ℕ+) (d : Fin h)
    (vIdx : Fin (levelCard h c d.1)) (r : Fin ((c d : ℕ) - 1)) :
    inner ℝ (specBasisVec h c (.inl ())) (specBasisVec h c (.inr ⟨d, vIdx, r⟩)) = 0 := by
  rw [PiLp.inner_apply]
  have hfac : ∑ x : ↥(levelRegularBoundary h c),
      inner ℝ (specBasisVec h c (.inl ()) x) (specBasisVec h c (.inr ⟨d, vIdx, r⟩) x) =
      ((1 / Real.sqrt (levelSpanProd c (d.1 + 1) h)) * (1 / Real.sqrt (levelCard h c h))) *
        ∑ x : ↥(levelRegularBoundary h c),
          levelEigenfunction c d vIdx (zeroSumBasisVec (c d) r) x.1 * 1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [specBasisVec, RCLike.inner_apply, starRingEnd_apply, star_trivial, PiLp.toLp_apply]
    ring
  rw [hfac, sum_levelEigenfunction_mul]
  simp [← Finset.sum_mul, sum_zeroSumBasisVec]

private lemma inner_specBasisVec_inr_of_le {h : ℕ} (c : Fin h → ℕ+) {d₁ d₂ : Fin h}
    (hd : d₁.1 ≤ d₂.1) (v₁ : Fin (levelCard h c d₁.1)) (r₁ : Fin ((c d₁ : ℕ) - 1))
    (v₂ : Fin (levelCard h c d₂.1)) (r₂ : Fin ((c d₂ : ℕ) - 1)) :
    inner ℝ (specBasisVec h c (.inr ⟨d₁, v₁, r₁⟩)) (specBasisVec h c (.inr ⟨d₂, v₂, r₂⟩)) =
      if (⟨d₁, v₁, r₁⟩ : Σ d : Fin h, Fin (levelCard h c d.1) × Fin ((c d : ℕ) - 1)) =
          ⟨d₂, v₂, r₂⟩ then 1 else 0 := by
  rw [PiLp.inner_apply]
  simp only [specBasisVec, RCLike.inner_apply, starRingEnd_apply, star_trivial, PiLp.toLp_apply,
    one_div]
  rcases eq_or_lt_of_le hd with heq | hlt
  · have hd_eq : d₁ = d₂ := Fin.ext heq; subst hd_eq
    have hS1_pos : (0 : ℝ) < levelSpanProd c (d₁.1 + 1) h :=
      Nat.cast_pos.mpr (levelSpanProd_pos c (d₁.1 + 1) h)
    let cS : ℝ := (Real.sqrt (levelSpanProd c (d₁.1 + 1) h))⁻¹
    change ∑ x : ↥(levelRegularBoundary h c),
      (cS * levelEigenfunction c d₁ v₂ (zeroSumBasisVec (c d₁) r₂) x.1) *
      (cS * levelEigenfunction c d₁ v₁ (zeroSumBasisVec (c d₁) r₁) x.1) = _
    have hfact : ∑ x : ↥(levelRegularBoundary h c),
        (cS * levelEigenfunction c d₁ v₂ (zeroSumBasisVec (c d₁) r₂) x.1) *
        (cS * levelEigenfunction c d₁ v₁ (zeroSumBasisVec (c d₁) r₁) x.1) =
        (levelSpanProd c (d₁.1 + 1) h : ℝ)⁻¹ * ∑ x : ↥(levelRegularBoundary h c),
          levelEigenfunction c d₁ v₂ (zeroSumBasisVec (c d₁) r₂) x.1 *
            levelEigenfunction c d₁ v₁ (zeroSumBasisVec (c d₁) r₁) x.1 := by
      rw [show (levelSpanProd c (d₁.1 + 1) h : ℝ)⁻¹ = cS * cS by
        dsimp only [cS]; rw [← mul_inv, Real.mul_self_sqrt hS1_pos.le], Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfact, sum_levelEigenfunction_mul]
    by_cases hv : v₁ = v₂
    · subst hv
      have hinner : ∑ p : Fin (c d₁), zeroSumBasisVec (c d₁) r₂ p *
          ∑ q : Fin (levelSpanProd c (d₁.1 + 1) h),
            levelEigenfunction c d₁ v₁ (zeroSumBasisVec (c d₁) r₁)
              (blockLeafEquiv c d₁ (v₁, p, q)).1 = (levelSpanProd c (d₁.1 + 1) h : ℝ) *
            ∑ p : Fin (c d₁), zeroSumBasisVec (c d₁) r₁ p * zeroSumBasisVec (c d₁) r₂ p := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [levelEigenfunction_blockLeafEquiv, ↓reduceIte, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]; ring
      rw [hinner, ← mul_assoc, inv_mul_cancel₀ hS1_pos.ne', one_mul, sum_zeroSumBasisVec_mul]
      by_cases hr : r₁ = r₂
      · subst hr; simp
      · simp [hr]
    · have hzero : ∑ p : Fin (c d₁), zeroSumBasisVec (c d₁) r₂ p *
          ∑ q : Fin (levelSpanProd c (d₁.1 + 1) h),
            levelEigenfunction c d₁ v₁ (zeroSumBasisVec (c d₁) r₁)
              (blockLeafEquiv c d₁ (v₂, p, q)).1 = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          simp [levelEigenfunction_blockLeafEquiv, ite_eq_right (Ne.symm hv)]
      have hne : (⟨d₁, v₁, r₁⟩ : Σ d : Fin h, Fin (levelCard h c d.1) × Fin ((c d : ℕ) - 1)) ≠
          ⟨d₁, v₂, r₂⟩ := by rintro ⟨⟩; exact hv rfl
      rw [hzero, mul_zero, ite_eq_right hne]
  · obtain ⟨C, hC⟩ := levelEigenfunction_blockLeafEquiv_of_lt c hlt v₁
      (zeroSumBasisVec (c d₁) r₁) v₂
    have hne : (⟨d₁, v₁, r₁⟩ : Σ d : Fin h, Fin (levelCard h c d.1) × Fin ((c d : ℕ) - 1)) ≠
        ⟨d₂, v₂, r₂⟩ := by rintro ⟨⟩; exact lt_irrefl _ hlt
    let cS₁ : ℝ := (Real.sqrt (levelSpanProd c (d₁.1 + 1) h))⁻¹
    let cS₂ : ℝ := (Real.sqrt (levelSpanProd c (d₂.1 + 1) h))⁻¹
    change ∑ x : ↥(levelRegularBoundary h c),
      (cS₂ * levelEigenfunction c d₂ v₂ (zeroSumBasisVec (c d₂) r₂) x.1) *
      (cS₁ * levelEigenfunction c d₁ v₁ (zeroSumBasisVec (c d₁) r₁) x.1) = _
    have hmul : ∑ x : ↥(levelRegularBoundary h c),
        (cS₂ * levelEigenfunction c d₂ v₂ (zeroSumBasisVec (c d₂) r₂) x.1) *
        (cS₁ * levelEigenfunction c d₁ v₁ (zeroSumBasisVec (c d₁) r₁) x.1) =
        (cS₂ * cS₁) * ∑ x : ↥(levelRegularBoundary h c),
          levelEigenfunction c d₂ v₂ (zeroSumBasisVec (c d₂) r₂) x.1 *
            levelEigenfunction c d₁ v₁ (zeroSumBasisVec (c d₁) r₁) x.1 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [ite_eq_right hne, hmul, sum_levelEigenfunction_mul]
    simp [hC, ← mul_assoc, ← Finset.sum_mul, sum_zeroSumBasisVec]

private lemma orthonormal_specBasisVec (h : ℕ) (c : Fin h → ℕ+) :
    Orthonormal ℝ (specBasisVec h c) := by
  rw [orthonormal_iff_ite]; intro i j
  rcases i with ⟨⟩ | ⟨d₁, v₁, r₁⟩ <;> rcases j with ⟨⟩ | ⟨d₂, v₂, r₂⟩
  · have hN_pos : (0 : ℝ) < levelCard h c h := Nat.cast_pos.mpr (levelCard_pos le_rfl)
    rw [PiLp.inner_apply]
    simp only [specBasisVec, RCLike.inner_apply, starRingEnd_apply, star_trivial, PiLp.toLp_apply,
      one_div, Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_levelRegularBoundary,
      nsmul_eq_mul, ↓reduceIte]
    rw [← mul_inv, Real.mul_self_sqrt hN_pos.le, mul_inv_cancel₀ hN_pos.ne']
  · simpa using inner_specBasisVec_inl_inr c d₂ v₂ r₂
  · rw [real_inner_comm]; simpa using inner_specBasisVec_inl_inr c d₁ v₁ r₁
  · rcases le_total d₁.1 d₂.1 with hle | hle
    · rw [inner_specBasisVec_inr_of_le c hle v₁ r₁ v₂ r₂]
      exact if_congr Sum.inr_injective.eq_iff.symm rfl rfl
    · rw [real_inner_comm, inner_specBasisVec_inr_of_le c hle v₂ r₂ v₁ r₁]
      exact if_congr (eq_comm.trans Sum.inr_injective.eq_iff.symm) rfl rfl

private noncomputable def specBasis (h : ℕ) (c : Fin h → ℕ+) :
    OrthonormalBasis (SpecIdx c) ℝ (EuclideanSpace ℝ ↥(levelRegularBoundary h c)) :=
  OrthonormalBasis.mk (orthonormal_specBasisVec h c) (by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card (orthonormal_specBasisVec h c).linearIndependent,
      card_specIdx, finrank_euclideanSpace, Fintype.card_coe, card_levelRegularBoundary])

private noncomputable def specEigval {h : ℕ} (c : Fin h → ℕ+) : SpecIdx c → ℝ
  | .inl () => 0
  | .inr ⟨d, _, _⟩ => levelEigenvalue c (h - d.1)

private lemma dtnMatrix_toEuclideanLin_specBasis (h : ℕ) (c : Fin h → ℕ+) (i : SpecIdx c) :
    (dtnMatrix (balancedTree h c) (levelRegularBoundary h c)).toEuclideanLin (specBasis h c i) =
      specEigval c i • specBasis h c i := by
  have hcoe : specBasis h c i = specBasisVec h c i := by simp [specBasis]
  rw [hcoe]
  rcases i with ⟨⟩ | ⟨d, vIdx, r⟩
  · have hmul : dtnMatrix (balancedTree h c) (levelRegularBoundary h c) *ᵥ
        (fun _ ↦ 1 / Real.sqrt (levelCard h c h)) = 0 := by
      rw [show (fun _ : ↥(levelRegularBoundary h c) ↦ 1 / Real.sqrt (levelCard h c h)) =
        (1 / Real.sqrt (levelCard h c h)) • (1 : ↥(levelRegularBoundary h c) → ℝ) by ext _; simp,
        Matrix.mulVec_smul, dtnMatrix_mulVec_one (balancedTree_isTree h c).connected
          (levelRegularBoundary_nonempty h c), smul_zero]
    ext x
    simp only [Matrix.toLpLin_apply, specBasisVec, hmul, PiLp.zero_apply, Pi.zero_apply,
      specEigval, zero_smul]
  · have hα_ne : zeroSumBasisVec (c d) r ≠ 0 := fun h0 ↦ by
      have h1 := sum_zeroSumBasisVec_mul (c d) r r; simp [h0] at h1
    have hmv := ((isSteklovEigenfunction_iff_dtnMatrix (balancedTree_isTree h c).connected
      (levelRegularBoundary_nonempty h c) (levelEigenvalue c (h - d.1))
      (levelEigenfunction c d vIdx (zeroSumBasisVec (c d) r))).mp
      (isSteklovEigenfunction_levelEigenfunction c d vIdx hα_ne
        (sum_zeroSumBasisVec (c d) r))).2.2
    have hsc : (fun x : ↥(levelRegularBoundary h c) ↦
        (1 / Real.sqrt (levelSpanProd c (d.1 + 1) h)) *
          levelEigenfunction c d vIdx (zeroSumBasisVec (c d) r) x.1) =
        (1 / Real.sqrt (levelSpanProd c (d.1 + 1) h)) •
          (fun x : ↥(levelRegularBoundary h c) ↦
            levelEigenfunction c d vIdx (zeroSumBasisVec (c d) r) x.1) := by ext _; rfl
    ext x
    simp only [Matrix.toLpLin_apply, specBasisVec, specEigval, PiLp.smul_apply, smul_eq_mul,
      hsc, Matrix.mulVec_smul, hmv, Pi.smul_apply]
    ring

private lemma balancedTree_steklovEigenvalue_equiv (h : ℕ) (c : Fin h → ℕ+) :
    ∃ ψ : Fin (levelRegularBoundary h c).card ≃ SpecIdx c,
      ∀ k : Fin (levelRegularBoundary h c).card,
        (balancedTree h c).steklovEigenvalue (levelRegularBoundary h c) (k.1 + 1) =
          specEigval c (ψ k) := by
  let Λ := dtnMatrix (balancedTree h c) (levelRegularBoundary h c)
  have hΛ := isHermitian_dtnMatrix (balancedTree h c) (levelRegularBoundary h c)
  let N := Fintype.card ↥(levelRegularBoundary h c)
  have hcard : N = Fintype.card (SpecIdx c) := by
    dsimp only [N]; rw [card_specIdx, Fintype.card_coe, card_levelRegularBoundary]
  let eIdx : Fin N ≃ SpecIdx c := (Fintype.equivFinOfCardEq hcard.symm).symm
  let σ : Equiv.Perm (Fin N) := Tuple.sortDesc (specEigval c ∘ eIdx)
  let w : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ ↥(levelRegularBoundary h c)) :=
    (specBasis h c).reindex (eIdx.symm.trans σ.symm)
  have hw : ∀ i : Fin N, Λ.toEuclideanLin (w i) = ((specEigval c ∘ eIdx ∘ σ) i) • w i := fun i ↦ by
    simp only [w, OrthonormalBasis.reindex_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
      Function.comp_apply]
    exact dtnMatrix_toEuclideanLin_specBasis h c (eIdx (σ i))
  have heig := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hΛ) finrank_euclideanSpace w
    (Tuple.antitone_sortDesc (specEigval c ∘ eIdx)) hw
  let eCard : Fin (levelRegularBoundary h c).card ≃ Fin N := finCongr (Fintype.card_coe _).symm
  refine ⟨eCard.trans (Fin.revPerm.trans (σ.trans eIdx)), fun k ↦ ?_⟩
  rw [show k.1 + 1 = (eCard k).1 + 1 from rfl,
    ← eigenvaluesInc_dtnMatrix_eq_steklovEigenvalue (balancedTree_isTree h c).connected
      (levelRegularBoundary_nonempty h c) (eCard k), Matrix.IsHermitian.eigenvaluesInc_def]
  change (Matrix.isSymmetric_toEuclideanLin_iff.mpr hΛ).eigenvalues
    finrank_euclideanSpace (eCard k).rev = _
  rw [heig]; rfl

private lemma card_filter_specEigval {h : ℕ} (c : Fin h → ℕ+) (r : ℝ) :
    (Finset.univ.filter fun s : SpecIdx c ↦ specEigval c s = r).card =
      (if r = 0 then 1 else 0) + ∑ d : Fin h, if r = levelEigenvalue c (h - d.1) then
        levelCard h c d.1 * ((c d : ℕ) - 1) else 0 := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_unique]
  congr 1
  · simp [specEigval, eq_comm]
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [Fintype.sum_prod_type]; simp [specEigval, eq_comm]

private lemma card_filter_eq_of_equiv_specIdx {α : Type*} [Fintype α] {h : ℕ} {c : Fin h → ℕ+}
    {f : α → ℝ} (ψ : α ≃ SpecIdx c) (hψ : ∀ k, f k = specEigval c (ψ k)) (r : ℝ) :
    (Finset.univ.filter fun k ↦ f k = r).card =
      (Finset.univ.filter fun s : SpecIdx c ↦ specEigval c s = r).card :=
  Finset.card_bij (fun k _ ↦ ψ k)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ k ▸ (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ hEq ↦ ψ.injective hEq)
    (fun s hs ↦ ⟨ψ.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [hψ, ψ.apply_symm_apply]; exact (Finset.mem_filter.mp hs).2⟩, ψ.apply_symm_apply s⟩)

private lemma map_univ_eq_of_equiv_specIdx {α : Type*} [Fintype α] {h : ℕ} {c : Fin h → ℕ+}
    {f : α → ℝ} (ψ : α ≃ SpecIdx c) (hψ : ∀ k, f k = specEigval c (ψ k)) :
    Finset.univ.val.map f = 0 ::ₘ ∑ d : Fin h,
      Multiset.replicate (levelCard h c d.1 * ((c d : ℕ) - 1)) (levelEigenvalue c (h - d.1)) := by
  rw [Multiset.ext]; intro r
  have hlhs : Multiset.count r (Finset.univ.val.map f) =
      (Finset.univ.filter fun s : SpecIdx c ↦ specEigval c s = r).card := by
    rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
      ← card_filter_eq_of_equiv_specIdx ψ hψ r]
    congr 1; ext k; simp [eq_comm]
  rw [hlhs, card_filter_specEigval]
  simp only [Multiset.count_cons, Multiset.count_sum', Multiset.count_replicate, eq_comm]; ring

private lemma card_filter_eq_zero_of_equiv_specIdx {α : Type*} [Fintype α] {h : ℕ} {c : Fin h → ℕ+}
    {f : α → ℝ} (ψ : α ≃ SpecIdx c) (hψ : ∀ k, f k = specEigval c (ψ k)) :
    (Finset.univ.filter fun k ↦ f k = 0).card = 1 := by
  rw [card_filter_eq_of_equiv_specIdx ψ hψ 0, card_filter_specEigval, ite_eq_left rfl,
    Finset.sum_eq_zero fun d _ ↦ ite_eq_right (levelEigenvalue_pos c (by omega) (by omega)).ne,
    add_zero]

private lemma card_filter_eq_levelEigenvalue_of_equiv_specIdx {α : Type*} [Fintype α] {h : ℕ}
    {c : Fin h → ℕ+} {f : α → ℝ} (ψ : α ≃ SpecIdx c) (hψ : ∀ k, f k = specEigval c (ψ k))
    {j : ℕ} (hj1 : 1 ≤ j) (hjh : j ≤ h) :
    (Finset.univ.filter fun k ↦ f k = levelEigenvalue c j).card =
      ((c ⟨h - j, by omega⟩ : ℕ) - 1) * levelCard h c (h - j) := by
  let d₀ : Fin h := ⟨h - j, by omega⟩
  rw [card_filter_eq_of_equiv_specIdx ψ hψ, card_filter_specEigval,
    ite_eq_right (levelEigenvalue_pos c hj1 hjh).ne', zero_add, Finset.sum_eq_single d₀]
  · rw [ite_eq_left (congrArg (levelEigenvalue c) (by dsimp only [d₀]; omega))]; exact mul_comm _ _
  · intro d _ hdne
    refine ite_eq_right fun heq ↦ hdne (Fin.ext ?_)
    rcases lt_trichotomy (h - d.1) j with hlt | hEq | hgt
    · exact False.elim ((levelEigenvalue_strictAnti c (by omega) hlt hjh).ne heq)
    · dsimp only [d₀]; omega
    · exact False.elim ((levelEigenvalue_strictAnti c hj1 hgt (by omega)).ne' heq)
  · intro hmem; exact (hmem (Finset.mem_univ d₀)).elim

/-- **Theorem `thm:levelspec` on `SimpleGraph.balancedTree h c`** (`final2.tex:323-330`):
the multiset of Steklov eigenvalues of `(balancedTree h c, levelRegularBoundary h c)` consists
of `0` (multiplicity `1`) and `levelEigenvalue c (h - d)` (multiplicity
`levelCard h c d * (c d - 1)`) over `d : Fin h`. -/
theorem balancedTree_steklovSpectrum_multiset (h : ℕ) (c : Fin h → ℕ+) :
    (Finset.univ.val.map fun k : Fin (levelRegularBoundary h c).card ↦
        (balancedTree h c).steklovEigenvalue (levelRegularBoundary h c) (k.1 + 1)) =
      0 ::ₘ ∑ d : Fin h,
        Multiset.replicate (levelCard h c d.1 * ((c d : ℕ) - 1)) (levelEigenvalue c (h - d.1)) := by
  obtain ⟨ψ, hψ⟩ := balancedTree_steklovEigenvalue_equiv h c
  exact map_univ_eq_of_equiv_specIdx ψ hψ

/-- Multiplicity of `0` in `(balancedTree h c, levelRegularBoundary h c)` is `1`. -/
theorem balancedTree_count_steklovEigenvalue_zero (h : ℕ) (c : Fin h → ℕ+) :
    (Finset.univ.filter fun k : Fin (levelRegularBoundary h c).card ↦
        (balancedTree h c).steklovEigenvalue (levelRegularBoundary h c) (k.1 + 1) = 0).card =
      1 := by
  obtain ⟨ψ, hψ⟩ := balancedTree_steklovEigenvalue_equiv h c
  exact card_filter_eq_zero_of_equiv_specIdx ψ hψ

/-- Multiplicity of `levelEigenvalue c j` (`1 ≤ j ≤ h`) in `(balancedTree h c,
levelRegularBoundary h c)` (`thm:levelspec`). -/
theorem balancedTree_count_steklovEigenvalue_eq_levelEigenvalue {h : ℕ} (c : Fin h → ℕ+)
    {j : ℕ} (hj1 : 1 ≤ j) (hjh : j ≤ h) :
    (Finset.univ.filter fun k : Fin (levelRegularBoundary h c).card ↦
        (balancedTree h c).steklovEigenvalue (levelRegularBoundary h c) (k.1 + 1) =
          levelEigenvalue c j).card =
      ((c ⟨h - j, by omega⟩ : ℕ) - 1) * levelCard h c (h - j) := by
  obtain ⟨ψ, hψ⟩ := balancedTree_steklovEigenvalue_equiv h c
  exact card_filter_eq_levelEigenvalue_of_equiv_specIdx ψ hψ hj1 hjh

/-- When `1 ≤ h` and `2 ≤ c 0`, `λ_2(balancedTree h c, levelRegularBoundary h c) =
levelEigenvalue c h` (`thm:levelspec`). -/
theorem balancedTree_steklovEigenvalue_two_of_two_le {h : ℕ} (hh : 1 ≤ h) {c : Fin h → ℕ+}
    (hc0 : 2 ≤ (c ⟨0, hh⟩ : ℕ)) :
    (balancedTree h c).steklovEigenvalue (levelRegularBoundary h c) 2 = levelEigenvalue c h := by
  have hN2 : 2 ≤ (levelRegularBoundary h c).card := by
    rw [card_levelRegularBoundary, ← levelCard_mul_levelSpanProd c hh le_rfl,
      levelCard_succ_of_lt hh, levelCard_zero, one_mul]
    exact hc0.trans (Nat.le_mul_of_pos_right (c ⟨0, hh⟩ : ℕ) (levelSpanProd_pos c 1 h))
  obtain ⟨ψ, hψ⟩ := balancedTree_steklovEigenvalue_equiv h c
  let f : Fin (levelRegularBoundary h c).card → ℝ := fun k ↦
    (balancedTree h c).steklovEigenvalue (levelRegularBoundary h c) (k.1 + 1)
  have hmono : Monotone f := fun a b hab ↦
    (balancedTree h c).steklovEigenvalue_mono (by omega) (by omega) (by have hb := b.isLt; omega)
  have hf0 : f ⟨0, by omega⟩ = 0 := by
    simpa [f] using (balancedTree h c).steklovEigenvalue_one_eq_zero
      (levelRegularBoundary_nonempty h c)
  have hk1_ne0 : f ⟨1, by omega⟩ ≠ 0 := fun h0 ↦ by
    have hcnt := balancedTree_count_steklovEigenvalue_zero h c
    have hne01 : (⟨0, by omega⟩ : Fin (levelRegularBoundary h c).card) ≠ ⟨1, by omega⟩ :=
      Fin.ne_of_val_ne Nat.zero_ne_one
    have h2 : 2 ≤ (Finset.univ.filter fun k ↦ f k = 0).card :=
      (Finset.card_pair hne01).symm.trans_le (Finset.card_le_card fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hf0
          · rw [Finset.mem_singleton.mp hx1]; exact h0⟩)
    dsimp only [f] at h2; rw [hcnt] at h2; omega
  have hlow : levelEigenvalue c h ≤ f ⟨1, by omega⟩ := by
    rw [show f ⟨1, by omega⟩ = specEigval c (ψ ⟨1, by omega⟩) from hψ ⟨1, by omega⟩] at hk1_ne0 ⊢
    rcases hpk : ψ ⟨1, by omega⟩ with ⟨⟩ | s
    · exfalso; rw [hpk] at hk1_ne0; exact hk1_ne0 rfl
    · dsimp only [specEigval]
      rcases eq_or_lt_of_le (Nat.sub_le h s.1.1) with heq | hlt
      · rw [heq]
      · exact (levelEigenvalue_strictAnti c (by omega) hlt le_rfl).le
  let k₀ : Fin (levelRegularBoundary h c).card :=
    ψ.symm (.inr ⟨⟨0, hh⟩, ⟨0, by simp⟩, ⟨0, by omega⟩⟩)
  have hk₀ : f k₀ = levelEigenvalue c h := by
    dsimp only [f]; rw [hψ, ψ.apply_symm_apply]; simp [specEigval]
  have hk₀_ge1 : (⟨1, by omega⟩ : Fin (levelRegularBoundary h c).card) ≤ k₀ := by
    change 1 ≤ k₀.1; by_contra hlt1
    have h0 : k₀ = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp (Nat.not_le.mp hlt1))
    rw [h0, hf0] at hk₀; exact (levelEigenvalue_pos c hh le_rfl).ne hk₀
  have hupp : f ⟨1, by omega⟩ ≤ levelEigenvalue c h := hk₀ ▸ hmono hk₀_ge1
  exact le_antisymm hupp hlow

end SpectrumFormula

section ArbitraryBalancedTrees

private lemma iso_steklovUpperBounds {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (B : Finset V) (k : ℕ) :
    G.steklovUpperBounds B k = H.steklovUpperBounds (B.map e.toEquiv.toEmbedding) k := by
  let φ : (V → ℝ) ≃ₗ[ℝ] (W → ℝ) :=
    { toFun := fun f w ↦ f (e.symm w), invFun := fun g v ↦ g (e v)
      left_inv := fun f ↦ by ext v; simp, right_inv := fun g ↦ by ext w; simp
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have henergy : ∀ f : V → ℝ, H.edgeDirichletEnergy (φ f) = G.edgeDirichletEnergy f := fun f ↦ by
    rw [edgeDirichletEnergy_def, edgeDirichletEnergy_def]; congr 1
    refine Fintype.sum_equiv e.symm.toEquiv _ _ fun x ↦
      Fintype.sum_equiv e.symm.toEquiv _ _ fun y ↦ by simp [φ, e.symm.map_adj_iff]
  have hnorm : ∀ f : V → ℝ,
      boundaryNormSq (B.map e.toEquiv.toEmbedding) (φ f) = boundaryNormSq B f := fun f ↦ by
    rw [boundaryNormSq_def, boundaryNormSq_def, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [φ]
  ext r; simp only [mem_steklovUpperBounds_iff]; constructor
  · rintro ⟨U, hUdim, hUinj, hUbd⟩
    refine ⟨U.map φ.toLinearMap, (LinearEquiv.finrank_map_eq φ U).trans hUdim, ?_, ?_⟩
    · intro g hg h0; obtain ⟨f, hfU, rfl⟩ := Submodule.mem_map.mp hg
      simp [hUinj f hfU fun x hx ↦ by simpa [φ] using h0 (e x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)]
    · intro g hg; obtain ⟨f, hfU, rfl⟩ := Submodule.mem_map.mp hg
      change H.edgeDirichletEnergy (φ f) ≤ r * boundaryNormSq (B.map e.toEquiv.toEmbedding) (φ f)
      rw [henergy, hnorm]; exact hUbd f hfU
  · rintro ⟨U, hUdim, hUinj, hUbd⟩
    refine ⟨U.map φ.symm.toLinearMap, (LinearEquiv.finrank_map_eq φ.symm U).trans hUdim, ?_, ?_⟩
    · intro f hf h0; obtain ⟨g, hgU, rfl⟩ := Submodule.mem_map.mp hf
      simp [hUinj g hgU fun w hw ↦ by obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw; exact h0 x hx]
    · intro f hf; obtain ⟨g, hgU, rfl⟩ := Submodule.mem_map.mp hf
      change G.edgeDirichletEnergy (φ.symm g) ≤ r * boundaryNormSq B (φ.symm g)
      rw [← henergy (φ.symm g), ← hnorm (φ.symm g), φ.apply_symm_apply]; exact hUbd g hgU

/-- Graph isomorphisms preserve variational Steklov eigenvalues along boundary transport. -/
theorem Iso.steklovEigenvalue_map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (B : Finset V) (k : ℕ) :
    G.steklovEigenvalue B k = H.steklovEigenvalue (B.map e.toEquiv.toEmbedding) k := by
  rw [steklovEigenvalue_def, steklovEigenvalue_def, iso_steklovUpperBounds e B k]

private lemma iso_leafFinset_map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : H.leafFinset = G.leafFinset.map e.toEquiv.toEmbedding := by
  classical
  ext w; rw [Finset.mem_map, H.mem_leafFinset, H.isLeaf_iff_degree_eq_one]
  refine ⟨fun hw ↦ ⟨e.symm w, G.mem_leafFinset.mpr (G.isLeaf_iff_degree_eq_one.mpr
    (by simpa [e.degree_eq (e.symm w)] using hw)), e.apply_symm_apply w⟩, ?_⟩
  rintro ⟨v, hv, rfl⟩
  exact (e.degree_eq v).trans (G.isLeaf_iff_degree_eq_one.mp (G.mem_leafFinset.mp hv))

private noncomputable def sigmaChildrenLevelEquivLocal {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (k : ℕ) :
    (Σ p : {v : V // G.vertexLength o v = k}, hG.children o p.1) ≃
      {w : V // G.vertexLength o w = k + 1} where
  toFun q := ⟨q.2.1, by rw [q.2.2.vertexLength_eq, q.1.2]⟩
  invFun w :=
    have hwne : w.1 ≠ o := fun h ↦ by have := w.2; rw [h, vertexLength_self] at this; omega
    ⟨⟨hG.treeParent o w.1, by have := hG.vertexLength_treeParent_add_one hwne; have := w.2; omega⟩,
      ⟨w.1, hG.isChild_treeParent hwne⟩⟩
  left_inv q := by
    rcases q with ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    have hpar : hG.treeParent o w = v := hG.isAncestor_treeParent_of_isChild hw
    refine Sigma.ext (Subtype.ext hpar)
      ((Subtype.heq_iff_coe_eq fun x ↦ by simp only [hG.mem_children_iff, hpar]).mpr rfl)
  right_inv _ := Subtype.ext rfl

private noncomputable def levelEquivBalancedTreeLocal {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {o : V} {l : ℕ} {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) :
    ∀ (k : ℕ), k ≤ l → Fin (levelCard l c k) ≃ {v : V // G.vertexLength o v = k}
  | 0, _ =>
    { toFun := fun _ ↦ ⟨o, vertexLength_self G o⟩
      invFun := fun _ ↦ Fin.cast (levelCard_zero l c).symm 0
      left_inv := fun i ↦ Fin.ext (by have hlt : i.val < 1 := i.isLt; simp; omega)
      right_inv := fun v ↦ Subtype.ext (hG.vertexLength_eq_zero_iff.mp v.2).symm }
  | k + 1, hk =>
    let hkl : k < l := Nat.lt_of_succ_le hk
    let f : Fin (levelCard l c k) ≃ {v : V // G.vertexLength o v = k} :=
      levelEquivBalancedTreeLocal hG hbal k (Nat.le_of_succ_le hk)
    let g (i : Fin (levelCard l c k)) : Fin (c ⟨k, hkl⟩ : ℕ) ≃ hG.children o (f i).1 := by
      classical
      have := (hbal.2 ⟨k, hkl⟩ (f i).1 (f i).2).1.fintype
      exact (Fintype.equivFinOfCardEq
        (Nat.card_eq_fintype_card.symm.trans (hbal.2 ⟨k, hkl⟩ (f i).1 (f i).2).2)).symm
    (finCongr (levelCard_succ_of_lt hkl)).trans
      (finProdFinEquiv.symm.trans
        (((Equiv.sigmaEquivProd (Fin (levelCard l c k)) (Fin (c ⟨k, hkl⟩ : ℕ))).symm.trans
          (Equiv.sigmaCongr f g)).trans
            (sigmaChildrenLevelEquivLocal hG o k)))

private lemma div_lt_levelCardLocal {l : ℕ} {c : Fin l → ℕ+} {k : ℕ} (hk : k < l) {m : ℕ}
    (hm : m < levelCard l c (k + 1)) : m / (c ⟨k, hk⟩ : ℕ) < levelCard l c k :=
  Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← levelCard_succ_of_lt hk])

private lemma levelEquivBalancedTreeLocal_isChild {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {o : V} {l : ℕ} {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c)
    {k : ℕ} (hk : k + 1 ≤ l) (j : Fin (levelCard l c (k + 1))) :
    hG.IsChild o
      (levelEquivBalancedTreeLocal hG hbal k (Nat.le_of_succ_le hk)
        ⟨j.val / (c ⟨k, Nat.lt_of_succ_le hk⟩ : ℕ),
          div_lt_levelCardLocal (Nat.lt_of_succ_le hk) j.isLt⟩).1
      (levelEquivBalancedTreeLocal hG hbal (k + 1) hk j).1 := by
  dsimp only [levelEquivBalancedTreeLocal, sigmaChildrenLevelEquivLocal, Equiv.sigmaCongr,
    Equiv.sigmaCongrRight, Equiv.sigmaCongrLeft, Equiv.sigmaEquivProd, Equiv.trans_apply,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, finProdFinEquiv_symm_apply, finCongr_apply, Fin.divNat]
  exact Subtype.prop _

private lemma levelEquivBalancedTreeLocal_cast {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {o : V} {l : ℕ} {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ l) (hk₂ : k₂ ≤ l) (heq : k₁ = k₂) (i : Fin (levelCard l c k₁)) :
    (levelEquivBalancedTreeLocal hG hbal k₁ hk₁ i).1 =
      (levelEquivBalancedTreeLocal hG hbal k₂ hk₂
        (Fin.cast (congrArg (levelCard l c) heq) i)).1 := by
  subst heq; rfl

private lemma exists_iso_balancedTree_depthBoundary {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (o : V) {h : ℕ} {c : Fin h → ℕ+}
    (hbal : hT.IsBalancedTree o h c) :
    ∃ e : T ≃g balancedTree h c,
      (depthBoundary T o h).map e.toEquiv.toEmbedding = levelRegularBoundary h c := by
  classical
  let f : ∀ (k : ℕ), k ≤ h → Fin (levelCard h c k) ≃ {v : V // T.vertexLength o v = k} :=
    levelEquivBalancedTreeLocal hT hbal
  let e₀ : balancedTree h c ≃g T :=
    { toFun := fun u ↦ (f u.level.val (Nat.lt_succ_iff.mp u.level.isLt) u.idx).1
      invFun := fun v ↦
        ⟨⟨T.vertexLength o v, Nat.lt_succ_of_le (hbal.1 v)⟩,
          (f (T.vertexLength o v) (hbal.1 v)).symm ⟨v, rfl⟩⟩
      left_inv := fun u ↦ by
        have hlen := (f u.level.val (Nat.lt_succ_iff.mp u.level.isLt) u.idx).2
        refine BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext hlen, ?_⟩
        set w := f u.level.val (Nat.lt_succ_iff.mp u.level.isLt) u.idx
        have hsub :
            f (T.vertexLength o w.1) (hbal.1 w.1)
                (Fin.cast (congrArg (levelCard h c) hlen.symm) u.idx) = ⟨w.1, rfl⟩ :=
          Subtype.ext (levelEquivBalancedTreeLocal_cast hT hbal _ _ hlen.symm u.idx).symm
        have hinj := (f (T.vertexLength o w.1) (hbal.1 w.1)).symm_apply_eq.mpr hsub.symm
        simpa using congrArg Fin.val hinj
      right_inv := fun v ↦
        congrArg Subtype.val ((f (T.vertexLength o v) (hbal.1 v)).apply_symm_apply ⟨v, rfl⟩)
      map_rel_iff' := by
        intro u v
        have hchild_iff : ∀ (a b : BalancedTreeVertex h c),
            hT.IsChild o (f a.level.val (Nat.lt_succ_iff.mp a.level.isLt) a.idx).1
              (f b.level.val (Nat.lt_succ_iff.mp b.level.isLt) b.idx).1 ↔
            ∃ _ : b.level.val = a.level.val + 1,
              b.idx.val / (c ⟨a.level.val, by have := b.level.isLt; omega⟩ : ℕ) = a.idx.val := by
          intro a b
          set va := f a.level.val (Nat.lt_succ_iff.mp a.level.isLt) a.idx
          set vb := f b.level.val (Nat.lt_succ_iff.mp b.level.isLt) b.idx
          constructor
          · intro hc
            have hlen : b.level.val = a.level.val + 1 := by
              have h1 := hc.vertexLength_eq; rw [va.2, vb.2] at h1; exact h1
            refine ⟨hlen, ?_⟩
            have hlt_a : a.level.val < h := by have := b.level.isLt; omega
            let j' : Fin (levelCard h c (a.level.val + 1)) :=
              Fin.cast (congrArg (levelCard h c) hlen) b.idx
            have hc' := levelEquivBalancedTreeLocal_isChild hT hbal
              (by omega : a.level.val + 1 ≤ h) j'
            rw [← levelEquivBalancedTreeLocal_cast hT hbal (Nat.lt_succ_iff.mp b.level.isLt)
              (by omega : a.level.val + 1 ≤ h) hlen b.idx] at hc'
            have hinj := (f a.level.val (Nat.lt_succ_iff.mp a.level.isLt)).injective
              (Subtype.ext (hc.unique_parent hc'))
            simpa [j'] using (congrArg Fin.val hinj).symm
          · rintro ⟨hlen, hdiv⟩
            have hlt_a : a.level.val < h := by have := b.level.isLt; omega
            let j' : Fin (levelCard h c (a.level.val + 1)) :=
              Fin.cast (congrArg (levelCard h c) hlen) b.idx
            have hc' := levelEquivBalancedTreeLocal_isChild hT hbal
              (by omega : a.level.val + 1 ≤ h) j'
            have ha_eq : (⟨j'.val / (c ⟨a.level.val, hlt_a⟩ : ℕ),
                div_lt_levelCardLocal hlt_a j'.isLt⟩ : Fin (levelCard h c a.level.val)) = a.idx :=
              Fin.ext (by simpa [j'] using hdiv)
            rw [ha_eq, ← levelEquivBalancedTreeLocal_cast hT hbal (Nat.lt_succ_iff.mp b.level.isLt)
              (by omega : a.level.val + 1 ≤ h) hlen b.idx] at hc'; exact hc'
        rw [hT.adj_iff_isChild_or_isChild (o := o), balancedTree_adj_iff]
        simp only [Equiv.coe_fn_mk]; rw [hchild_iff u v, hchild_iff v u] }
  refine ⟨e₀.symm, ?_⟩
  ext u
  rw [Finset.mem_map, mem_levelRegularBoundary]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : T.vertexLength o v = h := (mem_depthBoundary T o h v).mp hv
    change (e₀.symm v).level.val = h
    simp [e₀, hv']
  · intro hu
    refine ⟨e₀ u, (mem_depthBoundary T o h (e₀ u)).mpr ?_, e₀.symm_apply_apply u⟩
    simpa [e₀, hu] using (f u.level.val (Nat.lt_succ_iff.mp u.level.isLt) u.idx).2

private lemma isBalancedTree_depthBoundary_steklovEigenvalue_equiv {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (o : V) {h : ℕ}
    {c : Fin h → ℕ+} (hbal : hT.IsBalancedTree o h c) :
    ∃ ψ : Fin (depthBoundary T o h).card ≃ SpecIdx c,
      ∀ k : Fin (depthBoundary T o h).card,
        T.steklovEigenvalue (depthBoundary T o h) (k.1 + 1) = specEigval c (ψ k) := by
  classical
  obtain ⟨e, hmap⟩ := exists_iso_balancedTree_depthBoundary hT o hbal
  obtain ⟨ψ₀, hψ₀⟩ := balancedTree_steklovEigenvalue_equiv h c
  let fc : Fin (depthBoundary T o h).card ≃ Fin (levelRegularBoundary h c).card :=
    finCongr (by rw [← hmap, Finset.card_map])
  exact ⟨fc.trans ψ₀, fun k ↦ by
    rw [Iso.steklovEigenvalue_map e (depthBoundary T o h) (k.1 + 1), hmap]; exact hψ₀ (fc k)⟩

/-- **Theorem 1.6 on the rooted depth-`h` boundary** (`final2.tex:255-261, 323-330`):
for any finite balanced tree `(T, hT, o)` of height `h` with arbitrary branching sequence
`c : Fin h → ℕ+` (including `c 0 = 1`), the Steklov spectrum of `(T, depthBoundary T o h)`
consists of `0` (multiplicity `1`) and `levelEigenvalue c (h - d)` (multiplicity
`levelCard h c d * (c d - 1)`) over `d : Fin h`. -/
theorem isBalancedTree_depthBoundary_steklovSpectrum_multiset {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (o : V) {h : ℕ}
    {c : Fin h → ℕ+} (hbal : hT.IsBalancedTree o h c) :
    (Finset.univ.val.map fun k : Fin (depthBoundary T o h).card ↦
        T.steklovEigenvalue (depthBoundary T o h) (k.1 + 1)) =
      0 ::ₘ ∑ d : Fin h,
        Multiset.replicate (levelCard h c d.1 * ((c d : ℕ) - 1)) (levelEigenvalue c (h - d.1)) := by
  obtain ⟨ψ, hψ⟩ := isBalancedTree_depthBoundary_steklovEigenvalue_equiv hT o hbal
  exact map_univ_eq_of_equiv_specIdx ψ hψ

/-- Multiplicity of `0` in `(T, depthBoundary T o h)` is `1` for any finite balanced tree
`(T, hT, o)` and any `c : Fin h → ℕ+`. -/
theorem isBalancedTree_depthBoundary_count_steklovEigenvalue_zero {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (o : V) {h : ℕ}
    {c : Fin h → ℕ+} (hbal : hT.IsBalancedTree o h c) :
    (Finset.univ.filter fun k : Fin (depthBoundary T o h).card ↦
        T.steklovEigenvalue (depthBoundary T o h) (k.1 + 1) = 0).card = 1 := by
  obtain ⟨ψ, hψ⟩ := isBalancedTree_depthBoundary_steklovEigenvalue_equiv hT o hbal
  exact card_filter_eq_zero_of_equiv_specIdx ψ hψ

/-- Multiplicity of `levelEigenvalue c j` (`1 ≤ j ≤ h`) in `(T, depthBoundary T o h)` for any
finite balanced tree `(T, hT, o)` and any `c : Fin h → ℕ+` (Theorem 1.6). -/
theorem isBalancedTree_depthBoundary_count_steklovEigenvalue_eq_levelEigenvalue
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (o : V)
    {h : ℕ} {c : Fin h → ℕ+} (hbal : hT.IsBalancedTree o h c) {j : ℕ} (hj1 : 1 ≤ j)
    (hjh : j ≤ h) :
    (Finset.univ.filter fun k : Fin (depthBoundary T o h).card ↦
        T.steklovEigenvalue (depthBoundary T o h) (k.1 + 1) = levelEigenvalue c j).card =
      ((c ⟨h - j, by omega⟩ : ℕ) - 1) * levelCard h c (h - j) := by
  obtain ⟨ψ, hψ⟩ := isBalancedTree_depthBoundary_steklovEigenvalue_equiv hT o hbal
  exact card_filter_eq_levelEigenvalue_of_equiv_specIdx ψ hψ hj1 hjh

private lemma isBalancedTree_steklovEigenvalue_equiv {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (o : V) {h : ℕ} (hh : 1 ≤ h)
    {c : Fin h → ℕ+} (hbal : hT.IsBalancedTree o h c) (hc0 : 2 ≤ (c ⟨0, hh⟩ : ℕ)) :
    ∃ ψ : Fin T.leafFinset.card ≃ SpecIdx c,
      ∀ k : Fin T.leafFinset.card,
        T.steklovEigenvalue T.leafFinset (k.1 + 1) = specEigval c (ψ k) := by
  classical
  obtain ⟨e⟩ := hbal.nonempty_iso_balancedTree
  have hleaf : T.leafFinset.map e.toEquiv.toEmbedding = levelRegularBoundary h c := by
    rw [← iso_leafFinset_map e, levelRegularBoundary_eq_leafFinset hh hc0]
  obtain ⟨ψ₀, hψ₀⟩ := balancedTree_steklovEigenvalue_equiv h c
  let fc : Fin T.leafFinset.card ≃ Fin (levelRegularBoundary h c).card :=
    finCongr (by rw [← hleaf, Finset.card_map])
  exact ⟨fc.trans ψ₀, fun k ↦ by
    rw [Iso.steklovEigenvalue_map e T.leafFinset (k.1 + 1), hleaf]; exact hψ₀ (fc k)⟩

/-- **Theorem `thm:levelspec` for an arbitrary balanced tree** `(T, hT, o)` of height `1 ≤ h`
with `2 ≤ c 0` and leaf boundary `T.leafFinset`. -/
theorem isBalancedTree_steklovSpectrum_multiset {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (o : V) {h : ℕ} (hh : 1 ≤ h)
    {c : Fin h → ℕ+} (hbal : hT.IsBalancedTree o h c) (hc0 : 2 ≤ (c ⟨0, hh⟩ : ℕ)) :
    (Finset.univ.val.map fun k : Fin T.leafFinset.card ↦
        T.steklovEigenvalue T.leafFinset (k.1 + 1)) =
      0 ::ₘ ∑ d : Fin h,
        Multiset.replicate (levelCard h c d.1 * ((c d : ℕ) - 1)) (levelEigenvalue c (h - d.1)) := by
  obtain ⟨ψ, hψ⟩ := isBalancedTree_steklovEigenvalue_equiv hT o hh hbal hc0
  exact map_univ_eq_of_equiv_specIdx ψ hψ

/-- Multiplicity of `0` in an arbitrary balanced tree `(T, hT, o)` with `2 ≤ c 0`. -/
theorem isBalancedTree_count_steklovEigenvalue_zero {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (o : V) {h : ℕ} (hh : 1 ≤ h)
    {c : Fin h → ℕ+} (hbal : hT.IsBalancedTree o h c) (hc0 : 2 ≤ (c ⟨0, hh⟩ : ℕ)) :
    (Finset.univ.filter fun k : Fin T.leafFinset.card ↦
        T.steklovEigenvalue T.leafFinset (k.1 + 1) = 0).card = 1 := by
  obtain ⟨ψ, hψ⟩ := isBalancedTree_steklovEigenvalue_equiv hT o hh hbal hc0
  exact card_filter_eq_zero_of_equiv_specIdx ψ hψ

/-- Multiplicity of `levelEigenvalue c j` (`1 ≤ j ≤ h`) in an arbitrary balanced tree
`(T, hT, o)` with `2 ≤ c 0` (`thm:levelspec`). -/
theorem isBalancedTree_count_steklovEigenvalue_eq_levelEigenvalue {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (o : V) {h : ℕ} (hh : 1 ≤ h)
    {c : Fin h → ℕ+} (hbal : hT.IsBalancedTree o h c) (hc0 : 2 ≤ (c ⟨0, hh⟩ : ℕ))
    {j : ℕ} (hj1 : 1 ≤ j) (hjh : j ≤ h) :
    (Finset.univ.filter fun k : Fin T.leafFinset.card ↦
        T.steklovEigenvalue T.leafFinset (k.1 + 1) = levelEigenvalue c j).card =
      ((c ⟨h - j, by omega⟩ : ℕ) - 1) * levelCard h c (h - j) := by
  obtain ⟨ψ, hψ⟩ := isBalancedTree_steklovEigenvalue_equiv hT o hh hbal hc0
  exact card_filter_eq_levelEigenvalue_of_equiv_specIdx ψ hψ hj1 hjh

/-- Second Steklov eigenvalue `λ_2(T, T.leafFinset)` of an arbitrary balanced tree `(T, hT, o)`
with `1 ≤ h` and `2 ≤ c 0` (`thm:levelspec`). -/
theorem isBalancedTree_steklovEigenvalue_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (o : V) {h : ℕ} (hh : 1 ≤ h)
    {c : Fin h → ℕ+} (hbal : hT.IsBalancedTree o h c) (hc0 : 2 ≤ (c ⟨0, hh⟩ : ℕ)) :
    T.steklovEigenvalue T.leafFinset 2 = levelEigenvalue c h := by
  classical
  obtain ⟨e⟩ := hbal.nonempty_iso_balancedTree
  rw [Iso.steklovEigenvalue_map e T.leafFinset 2, ← iso_leafFinset_map e,
    ← levelRegularBoundary_eq_leafFinset hh hc0]
  exact balancedTree_steklovEigenvalue_two_of_two_le hh hc0

end ArbitraryBalancedTrees

section CompleteMaryAndExample

/-- Closed formula `μ_j = (m - 1) / (m ^ j - 1)` for a constant branching sequence `c ≡ m`
(`2 ≤ m`, `1 ≤ j ≤ h`, `cor:mary`). -/
theorem levelEigenvalue_const {h : ℕ} {m : ℕ+} (hm : 2 ≤ (m : ℕ))
    {j : ℕ} (hj1 : 1 ≤ j) (hjh : j ≤ h) :
    levelEigenvalue (fun _ : Fin h ↦ m) j = ((m : ℝ) - 1) / ((m : ℝ) ^ j - 1) := by
  let d : Fin h := ⟨h - j, by omega⟩
  have hmu := levelEigenvalue_eq_fluxRho (fun _ : Fin h ↦ m) d
  rw [show h - d.1 = j by dsimp only [d]; omega] at hmu
  rw [hmu, fluxRho_def, fluxDenom_branchSubVec]
  have hm_real : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < (m : ℕ))
  have hpow_gt : (1 : ℝ) < (m : ℝ) ^ j := one_lt_pow₀ hm_real (by omega)
  have hsum : ∑ k ∈ Finset.Icc (d.1 + 1) h,
      (levelSpanProd (fun _ : Fin h ↦ m) k h : ℝ) = ∑ t ∈ Finset.range j, (m : ℝ) ^ t := by
    refine Finset.sum_bij (fun k _ ↦ h - k)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; dsimp only [d] at hk; omega)
      (fun k₁ hk₁ k₂ hk₂ hEq ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun t ht ↦ by
        rw [Finset.mem_range] at ht
        exact ⟨h - t, Finset.mem_Icc.mpr ⟨by dsimp only [d]; omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        rw [levelSpanProd_def, Finset.prod_congr rfl fun x hx ↦
          dite_eq_left (Finset.mem_Ico.mp hx).2, Finset.prod_const, Nat.card_Ico, Nat.cast_pow])
  have hpos : 0 < ∑ t ∈ Finset.range j, (m : ℝ) ^ t :=
    Finset.sum_pos (fun t _ ↦ pow_pos (by positivity) t) ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [hsum, div_eq_div_iff hpos.ne' (sub_ne_zero.mpr hpow_gt.ne'), one_mul,
    ← geom_sum_mul (m : ℝ) j, mul_comm]

/-- **Corollary `cor:mary` (spectrum multiset)** (`final2.tex:332-338`): the Steklov spectrum of
a complete `m`-ary tree (`2 ≤ m`, `1 ≤ h`) consists of `0` and `(m - 1) / (m ^ (h - d) - 1)`
with multiplicity `m ^ d * (m - 1)` for `d : Fin h`. -/
theorem completeMaryTree_steklovSpectrum_multiset {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (o : V) {h : ℕ} (hh : 1 ≤ h)
    {m : ℕ+} (hm : 2 ≤ (m : ℕ)) (hbal : hT.IsBalancedTree o h (fun _ ↦ m)) :
    (Finset.univ.val.map fun k : Fin T.leafFinset.card ↦
        T.steklovEigenvalue T.leafFinset (k.1 + 1)) =
      0 ::ₘ ∑ d : Fin h, Multiset.replicate ((m : ℕ) ^ d.1 * ((m : ℕ) - 1))
        (((m : ℝ) - 1) / ((m : ℝ) ^ (h - d.1) - 1)) := by
  rw [isBalancedTree_steklovSpectrum_multiset hT o hh hbal hm]; congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [levelCard_eq_prod (c := fun _ : Fin h ↦ m) (Nat.le_of_lt d.isLt),
    Finset.prod_const, Finset.card_fin, levelEigenvalue_const hm (by omega) (by omega)]

/-- **Corollary `cor:mary` (multiplicities)** (`final2.tex:332-338`): in a complete `m`-ary tree
(`2 ≤ m`, `1 ≤ h`), the eigenvalue `(m - 1) / (m ^ j - 1)` (`1 ≤ j ≤ h`) has multiplicity
`(m - 1) * m ^ (h - j)`. -/
theorem completeMaryTree_count_steklovEigenvalue {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (o : V) {h : ℕ} (hh : 1 ≤ h)
    {m : ℕ+} (hm : 2 ≤ (m : ℕ)) (hbal : hT.IsBalancedTree o h (fun _ ↦ m))
    {j : ℕ} (hj1 : 1 ≤ j) (hjh : j ≤ h) :
    (Finset.univ.filter fun k : Fin T.leafFinset.card ↦
        T.steklovEigenvalue T.leafFinset (k.1 + 1) =
          ((m : ℝ) - 1) / ((m : ℝ) ^ j - 1)).card =
      ((m : ℕ) - 1) * (m : ℕ) ^ (h - j) := by
  rw [← levelEigenvalue_const hm hj1 hjh,
    isBalancedTree_count_steklovEigenvalue_eq_levelEigenvalue hT o hh hbal hm hj1 hjh,
    levelCard_eq_prod (c := fun _ : Fin h ↦ m) (by omega : h - j ≤ h),
    Finset.prod_const, Finset.card_fin]

/-- **Corollary `cor:mary` (`λ_2`)** (`final2.tex:335-337`): for any complete `m`-ary tree
(`2 ≤ m`, `1 ≤ h`), `λ_2(T, T.leafFinset) = (m - 1) / (m ^ h - 1)`. -/
theorem completeMaryTree_steklovEigenvalue_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (o : V) {h : ℕ} (hh : 1 ≤ h)
    {m : ℕ+} (hm : 2 ≤ (m : ℕ)) (hbal : hT.IsBalancedTree o h (fun _ ↦ m)) :
    T.steklovEigenvalue T.leafFinset 2 = ((m : ℝ) - 1) / ((m : ℝ) ^ h - 1) := by
  rw [isBalancedTree_steklovEigenvalue_two hT o hh hbal hm, levelEigenvalue_const hm hh le_rfl]

/-- **Example `ex:nonconstant`** (`final2.tex:546-552`): comparing `c32 = (3, 2)` and
`c23 = (2, 3)` at height `2`. Both trees have `6` leaves, `λ_1 = 0`, `μ_1 = 1` (with
multiplicities `3` and `4`), and `λ_2(T(3, 2)) = 1 / 3` (multiplicity `2`) versus
`λ_2(T(2, 3)) = 1 / 4` (multiplicity `1`), so `1 / 4 < 1 / 3`. -/
theorem example_nonconstant_branching :
    let c32 : Fin 2 → ℕ+ := ![⟨3, by decide⟩, ⟨2, by decide⟩]
    let c23 : Fin 2 → ℕ+ := ![⟨2, by decide⟩, ⟨3, by decide⟩]
    (balancedTree 2 c32).leafFinset.card = 6 ∧
    (balancedTree 2 c23).leafFinset.card = 6 ∧
    (balancedTree 2 c32).steklovEigenvalue (balancedTree 2 c32).leafFinset 1 = 0 ∧
    (balancedTree 2 c32).steklovEigenvalue (balancedTree 2 c32).leafFinset 2 = (1 / 3 : ℝ) ∧
    (Finset.univ.filter fun k : Fin (balancedTree 2 c32).leafFinset.card ↦
        (balancedTree 2 c32).steklovEigenvalue (balancedTree 2 c32).leafFinset (k.1 + 1) =
          (1 / 3 : ℝ)).card = 2 ∧
    (Finset.univ.filter fun k : Fin (balancedTree 2 c32).leafFinset.card ↦
        (balancedTree 2 c32).steklovEigenvalue (balancedTree 2 c32).leafFinset (k.1 + 1) =
          1).card = 3 ∧
    (balancedTree 2 c23).steklovEigenvalue (balancedTree 2 c23).leafFinset 1 = 0 ∧
    (balancedTree 2 c23).steklovEigenvalue (balancedTree 2 c23).leafFinset 2 = (1 / 4 : ℝ) ∧
    (Finset.univ.filter fun k : Fin (balancedTree 2 c23).leafFinset.card ↦
        (balancedTree 2 c23).steklovEigenvalue (balancedTree 2 c23).leafFinset (k.1 + 1) =
          (1 / 4 : ℝ)).card = 1 ∧
    (Finset.univ.filter fun k : Fin (balancedTree 2 c23).leafFinset.card ↦
        (balancedTree 2 c23).steklovEigenvalue (balancedTree 2 c23).leafFinset (k.1 + 1) =
          1).card = 4 ∧
    (balancedTree 2 c23).steklovEigenvalue (balancedTree 2 c23).leafFinset 2 <
      (balancedTree 2 c32).steklovEigenvalue (balancedTree 2 c32).leafFinset 2 := by
  intro c32 c23
  have hleaf32 : (balancedTree 2 c32).leafFinset = levelRegularBoundary 2 c32 :=
    (levelRegularBoundary_eq_leafFinset (by omega : 1 ≤ 2) (by decide)).symm
  have hleaf23 : (balancedTree 2 c23).leafFinset = levelRegularBoundary 2 c23 :=
    (levelRegularBoundary_eq_leafFinset (by omega : 1 ≤ 2) (by decide)).symm
  have hmu32_2 : levelEigenvalue c32 2 = (1 / 3 : ℝ) := by
    rw [levelEigenvalue_of_mem _ (by omega) le_rfl, fluxRho_def, fluxDenom_branchSubVec]
    norm_num [Finset.sum_Icc_succ_top, levelSpanProd_def, c32]
  have hmu23_2 : levelEigenvalue c23 2 = (1 / 4 : ℝ) := by
    rw [levelEigenvalue_of_mem _ (by omega) le_rfl, fluxRho_def, fluxDenom_branchSubVec]
    norm_num [Finset.sum_Icc_succ_top, levelSpanProd_def, c23]
  have hl2_32 : (balancedTree 2 c32).steklovEigenvalue (balancedTree 2 c32).leafFinset 2 =
      (1 / 3 : ℝ) := by
    rw [hleaf32, balancedTree_steklovEigenvalue_two_of_two_le (by omega) (by decide), hmu32_2]
  have hl2_23 : (balancedTree 2 c23).steklovEigenvalue (balancedTree 2 c23).leafFinset 2 =
      (1 / 4 : ℝ) := by
    rw [hleaf23, balancedTree_steklovEigenvalue_two_of_two_le (by omega) (by decide), hmu23_2]
  have hcnt : ∀ (c : Fin 2 → ℕ+) (hc : 2 ≤ (c ⟨0, by omega⟩ : ℕ)) (j : ℕ) (hj1 : 1 ≤ j)
      (hj2 : j ≤ 2), (Finset.univ.filter fun k : Fin (balancedTree 2 c).leafFinset.card ↦
        (balancedTree 2 c).steklovEigenvalue (balancedTree 2 c).leafFinset (k.1 + 1) =
          levelEigenvalue c j).card = ((c ⟨2 - j, by omega⟩ : ℕ) - 1) * levelCard 2 c (2 - j) :=
    fun c hc j hj1 hj2 ↦ isBalancedTree_count_steklovEigenvalue_eq_levelEigenvalue
      (balancedTree_isTree 2 c) (balancedTreeRoot 2 c) (by omega)
      (IsTree.isBalancedTree_balancedTree 2 c) hc hj1 hj2
  refine ⟨?_, ?_, ?_, hl2_32, ?_, ?_, ?_, hl2_23, ?_, ?_, ?_⟩
  · rw [hleaf32, card_levelRegularBoundary, levelCard_succ_of_lt (by omega : 1 < 2),
      levelCard_succ_of_lt (by omega : 0 < 2), levelCard_zero]; rfl
  · rw [hleaf23, card_levelRegularBoundary, levelCard_succ_of_lt (by omega : 1 < 2),
      levelCard_succ_of_lt (by omega : 0 < 2), levelCard_zero]; rfl
  · exact (balancedTree 2 c32).steklovEigenvalue_one_eq_zero
      (by rw [hleaf32]; exact levelRegularBoundary_nonempty 2 c32)
  · rw [← hmu32_2, hcnt c32 (by decide) 2 (by omega) le_rfl]; rfl
  · rw [← levelEigenvalue_one (by omega : 1 ≤ 2) c32, hcnt c32 (by decide) 1 le_rfl (by omega)]
    norm_num [levelCard_succ_of_lt (by omega : 0 < 2), levelCard_zero, c32]
  · exact (balancedTree 2 c23).steklovEigenvalue_one_eq_zero
      (by rw [hleaf23]; exact levelRegularBoundary_nonempty 2 c23)
  · rw [← hmu23_2, hcnt c23 (by decide) 2 (by omega) le_rfl]; rfl
  · rw [← levelEigenvalue_one (by omega : 1 ≤ 2) c23, hcnt c23 (by decide) 1 le_rfl (by omega)]
    norm_num [levelCard_succ_of_lt (by omega : 0 < 2), levelCard_zero, c23]
  · rw [hl2_23, hl2_32]; norm_num

end CompleteMaryAndExample

end Papers.arxiv_2603_26251

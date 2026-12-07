module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori and Kazuyuki Sekitani,
   "A closer target setting approach to boundary problems with the Russell graph measure",
   arXiv:2605.05860 (v1), https://arxiv.org/abs/2605.05860. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_05860.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Facet Duality and Efficient Frontier Characterizations

This module formalizes the polyhedral facet presentation and frontier characterization lemmas
from Section 2 of Hori and Sekitani (`arXiv:2605.05860v1`):
- irredundant finite facet half-space presentations of the polyhedral superset $P$ via
  Minkowski–Weyl cone duality (`TauCeti.Geometry.Convex.Cone.MinkowskiWeyl`), together with
  membership in `TauCeti.IsConvexPolyhedron`;
- the equivalence
  $\partial^s(P) = \partial^w(P) \iff \forall l,\, (v^l, u^l) \in \mathbb{R}^{m+s}_{++}$;
- the hyperplane characterizations of $\partial^s(T_{\mathrm{VRS\text{-}TO}})$ and
  $\partial^w(T_{\mathrm{VRS\text{-}TO}}) \setminus \partial^s(T_{\mathrm{VRS\text{-}TO}})$.

## Main declarations

- `Papers.«arxiv-2605.05860».exists_facetPresentation_polyhedralPPS`,
  `Papers.«arxiv-2605.05860».polyhedralFacets`,
  `Papers.«arxiv-2605.05860».isConvexPolyhedron_polyhedralPPS`,
  `Papers.«arxiv-2605.05860».vrsTradeOffPPS_eq_facet_inter`.
- `Papers.«arxiv-2605.05860».FacetPresentation.mem_weakEffFrontier_iff`,
`Papers.«arxiv-2605.05860».FacetPresentation.strongEffFrontier_eq_weakEffFrontier_iff_normals_pos`,
  `Papers.«arxiv-2605.05860».strongEffFrontier_eq_weakEffFrontier_iff_normals_pos`,
  `Papers.«arxiv-2605.05860».mem_strongEffFrontier_vrsTradeOffPPS_iff`,
  `Papers.«arxiv-2605.05860».strongEffFrontier_vrsTradeOffPPS_eq_inter`,
  `Papers.«arxiv-2605.05860».mem_weakEffFrontier_sdiff_strongEffFrontier_iff`.

## Source correspondence

- Section 2 (Preliminaries):
  - Facet presentation (eq. `(3)`): `exists_facetPresentation_polyhedralPPS`, `polyhedralFacets`,
    `vrsTradeOffPPS_eq_facet_inter`.
  - Normal positivity (Lemma 2.1): `strongEffFrontier_eq_weakEffFrontier_iff_normals_pos`.
  - Frontier hyperplanes (Lemma 2.2(a)–(b)): `mem_strongEffFrontier_vrsTradeOffPPS_iff`,
    `strongEffFrontier_vrsTradeOffPPS_eq_inter`, `mem_weakEffFrontier_sdiff_strongEffFrontier_iff`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_05860

/-! ### Minkowski-Weyl facet presentation of the polyhedral superset -/

private lemma normal_ones_sum_pos {m s : ℕ} {v : Fin m → ℝ} {u : Fin s → ℝ}
    (hv0 : v ∈ nonnegOrthant m) (hu0 : u ∈ nonnegOrthant s) (hne : v ≠ 0 ∨ u ≠ 0) :
    0 < v ⬝ᵥ onesVec m + u ⬝ᵥ onesVec s := by
  rcases hne with hv | hu
  · exact add_pos_of_pos_of_nonneg
      (dotProduct_onesVec_pos_of_mem_nonnegNonzero
        (mem_nonnegNonzero_iff.mpr ⟨mem_nonnegOrthant_iff.mp hv0, hv⟩))
      (dotProduct_nonneg_of_mem_nonnegOrthant hu0 (onesVec_mem_nonnegOrthant s))
  · exact add_pos_of_nonneg_of_pos
      (dotProduct_nonneg_of_mem_nonnegOrthant hv0 (onesVec_mem_nonnegOrthant m))
      (dotProduct_onesVec_pos_of_mem_nonnegNonzero
        (mem_nonnegNonzero_iff.mpr ⟨mem_nonnegOrthant_iff.mp hu0, hu⟩))

private def affineSlack {m s : ℕ}
    (t : (Fin m → ℝ) × (Fin s → ℝ) × ℝ) (p : (Fin m → ℝ) × (Fin s → ℝ)) : ℝ :=
  t.1 ⬝ᵥ p.1 - t.2.1 ⬝ᵥ p.2 - t.2.2

private lemma affineSlack_combo {m s : ℕ} (t : (Fin m → ℝ) × (Fin s → ℝ) × ℝ)
    (p q : (Fin m → ℝ) × (Fin s → ℝ)) (α : ℝ) :
    affineSlack t ((1 - α) • p + α • q) =
      (1 - α) * affineSlack t p + α * affineSlack t q := by
  simp only [affineSlack, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

private lemma exists_segment_active_and_strict_other {m s L : ℕ}
    (g : Fin L → (Fin m → ℝ) × (Fin s → ℝ) × ℝ)
    {pint : (Fin m → ℝ) × (Fin s → ℝ)} (hpint : ∀ k, 0 < affineSlack (g k) pint)
    (l : Fin L) {q : (Fin m → ℝ) × (Fin s → ℝ)}
    (hql : affineSlack (g l) q < 0) (hqother : ∀ l' ≠ l, 0 ≤ affineSlack (g l') q) :
    ∃ z : (Fin m → ℝ) × (Fin s → ℝ), affineSlack (g l) z = 0 ∧
      ∀ l' ≠ l, 0 < affineSlack (g l') z := by
  have hgp : 0 < affineSlack (g l) pint := hpint l
  have hden : 0 < affineSlack (g l) pint - affineSlack (g l) q := by linarith
  let α : ℝ := affineSlack (g l) pint / (affineSlack (g l) pint - affineSlack (g l) q)
  have hα0 : 0 < α := div_pos hgp hden
  have h1α : 0 < 1 - α := by
    have heq : 1 - α = -affineSlack (g l) q / (affineSlack (g l) pint - affineSlack (g l) q) := by
      dsimp only [α]; field_simp [hden.ne']; ring
    rw [heq]; exact div_pos (neg_pos.mpr hql) hden
  refine ⟨(1 - α) • pint + α • q, ?_, fun l' hne ↦ ?_⟩
  · rw [affineSlack_combo]; dsimp only [α]; field_simp [hden.ne']; ring
  · rw [affineSlack_combo]
    exact add_pos_of_pos_of_nonneg (mul_pos h1α (hpint l')) (mul_nonneg hα0.le (hqother l' hne))

/-- If $P$ is nonempty, every facet $l$ of `F` admits $z \in P$ on the $l$-th hyperplane that
satisfies all other facet inequalities strictly. -/
theorem FacetPresentation.exists_mem_active_and_strict_other {m s : ℕ}
    {P : Set ((Fin m → ℝ) × (Fin s → ℝ))} (F : FacetPresentation P)
    (hne : P.Nonempty) (l : Fin F.numFacets) :
    ∃ z ∈ P, F.inputNormal l ⬝ᵥ z.1 - F.outputNormal l ⬝ᵥ z.2 - F.intercept l = 0 ∧
      ∀ l' ≠ l, F.inputNormal l' ⬝ᵥ z.1 - F.outputNormal l' ⬝ᵥ z.2 - F.intercept l' > 0 := by
  obtain ⟨p₀, hp₀⟩ := hne
  let g : Fin F.numFacets → (Fin m → ℝ) × (Fin s → ℝ) × ℝ :=
    fun k ↦ (F.inputNormal k, F.outputNormal k, F.intercept k)
  let pint : (Fin m → ℝ) × (Fin s → ℝ) := (p₀.1 + onesVec m, p₀.2 - onesVec s)
  have hpint : ∀ k, 0 < affineSlack (g k) pint := by
    intro k
    have hk0 := F.eval_nonneg hp₀ k
    have hksum := F.normal_sum_pos k
    have hexp : affineSlack (g k) pint =
        (F.inputNormal k ⬝ᵥ p₀.1 - F.outputNormal k ⬝ᵥ p₀.2 - F.intercept k) +
          (F.inputNormal k ⬝ᵥ onesVec m + F.outputNormal k ⬝ᵥ onesVec s) := by
      simp only [pint, g, affineSlack, dotProduct_add, dotProduct_sub]; ring
    linarith
  obtain ⟨q, hql, hqother⟩ := F.irredundant l
  obtain ⟨z, hzl, hzother⟩ := exists_segment_active_and_strict_other g hpint l hql hqother
  refine ⟨z, F.mem_iff.mpr fun k ↦ ?_, hzl, hzother⟩
  rcases eq_or_ne k l with rfl | hne'
  · exact hzl.ge
  · exact (hzother k hne').le

private def polyConeGen {n m s K : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    Fin n ⊕ Fin K ⊕ Fin m ⊕ Fin s → ((Fin m → ℝ) × (Fin s → ℝ)) × ℝ
  | .inl j => ((X j, Y j), 1)
  | .inr (.inl t) => ((fun i ↦ Rminus i t, fun r ↦ Rplus r t), 0)
  | .inr (.inr (.inl i)) => ((Pi.single i 1, 0), 0)
  | .inr (.inr (.inr r)) => ((0, -Pi.single r 1), 0)

private lemma sum_mul_single_one {d : ℕ} (w : Fin d → ℝ) (i : Fin d) :
    ∑ x : Fin d, w x * (Pi.single x (1 : ℝ) : Fin d → ℝ) i = w i := by
  rw [Fintype.sum_eq_single i]; · simp
  · intro x hxi; simp [Pi.single_eq_of_ne hxi.symm]

private lemma sum_mul_neg_single_one {d : ℕ} (w : Fin d → ℝ) (i : Fin d) :
    ∑ x : Fin d, w x * -(Pi.single x (1 : ℝ) : Fin d → ℝ) i = -w i := by
  rw [Fintype.sum_eq_single i]; · simp
  · intro x hxi; simp [Pi.single_eq_of_ne hxi.symm]

private lemma mem_polyhedralPPS_iff_mem_cone {n m s K : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ)
    (p : (Fin m → ℝ) × (Fin s → ℝ)) :
    p ∈ polyhedralPPS X Y Rminus Rplus ↔
      (p, (1 : ℝ)) ∈ PointedCone.hull ℝ (Set.range (polyConeGen X Y Rminus Rplus)) := by
  let gen := polyConeGen X Y Rminus Rplus
  let C := PointedCone.hull ℝ (Set.range gen)
  constructor
  · intro hp
    obtain ⟨lam, pi, hlam0, hlam1, hpi0, hx, hy⟩ := mem_polyhedralPPS_iff.mp hp
    let sx : Fin m → ℝ := fun i ↦ p.1 i - (∑ j, lam j • X j + Rminus *ᵥ pi) i
    let sy : Fin s → ℝ := fun r ↦ (∑ j, lam j • Y j + Rplus *ᵥ pi) r - p.2 r
    have hmem : ∀ idx, gen idx ∈ C := fun idx ↦ PointedCone.subset_hull (Set.mem_range_self idx)
    have h1 : ∑ j : Fin n, lam j • gen (.inl j) ∈ C :=
      C.sum_mem fun j _ ↦ PointedCone.smul_mem C (hlam0 j) (hmem (.inl j))
    have h2 : ∑ t : Fin K, pi t • gen (.inr (.inl t)) ∈ C :=
      C.sum_mem fun t _ ↦ PointedCone.smul_mem C (hpi0 t) (hmem (.inr (.inl t)))
    have h3 : ∑ i : Fin m, sx i • gen (.inr (.inr (.inl i))) ∈ C :=
      C.sum_mem fun i _ ↦ PointedCone.smul_mem C (sub_nonneg.mpr (hx i))
        (hmem (.inr (.inr (.inl i))))
    have h4 : ∑ r : Fin s, sy r • gen (.inr (.inr (.inr r))) ∈ C :=
      C.sum_mem fun r _ ↦ PointedCone.smul_mem C (sub_nonneg.mpr (hy r))
        (hmem (.inr (.inr (.inr r))))
    have hsum := C.add_mem (C.add_mem (C.add_mem h1 h2) h3) h4
    convert hsum using 1
    ext i
    · simp only [gen, polyConeGen, sx, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero,
        add_zero, Matrix.mulVec, dotProduct]
      rw [sum_mul_single_one]
      have hmul : ∑ t : Fin K, pi t * Rminus i t = ∑ t : Fin K, Rminus i t * pi t :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    · simp only [gen, polyConeGen, sy, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
        Prod.smul_fst, Prod.smul_snd, Finset.sum_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero, Matrix.mulVec,
        dotProduct]
      rw [sum_mul_neg_single_one]
      have hmul : ∑ t : Fin K, pi t * Rplus i t = ∑ t : Fin K, Rplus i t * pi t :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    · simp only [gen, polyConeGen, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul,
        mul_one, mul_zero, Finset.sum_const_zero, add_zero, hlam1]
  · intro hp
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp
    simp only [Fintype.sum_sum_type, ← Nonneg.coe_smul] at hc
    let lam : Fin n → ℝ := fun j ↦ (c (.inl j) : ℝ)
    let pi : Fin K → ℝ := fun t ↦ (c (.inr (.inl t)) : ℝ)
    refine mem_polyhedralPPS_iff.mpr ⟨lam, pi, fun j ↦ (c (.inl j)).property, ?_,
      fun t ↦ (c (.inr (.inl t))).property, ?_, ?_⟩
    · have hsnd := congrArg Prod.snd hc
      simpa [polyConeGen, Prod.snd_sum, ← Nonneg.coe_smul, lam] using hsnd
    · intro i
      have hfst := congrArg (fun w : ((Fin m → ℝ) × (Fin s → ℝ)) × ℝ ↦ w.1.1 i) hc
      simp only [polyConeGen, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero,
        add_zero, Matrix.mulVec, dotProduct] at hfst ⊢
      rw [sum_mul_single_one] at hfst
      have hnn : 0 ≤ (c (.inr (.inr (.inl i))) : ℝ) := (c (.inr (.inr (.inl i)))).property
      have hmul : ∑ t : Fin K, Rminus i t * pi t =
          ∑ t : Fin K, (c (.inr (.inl t)) : ℝ) * Rminus i t :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    · intro r
      have hfst := congrArg (fun w : ((Fin m → ℝ) × (Fin s → ℝ)) × ℝ ↦ w.1.2 r) hc
      simp only [polyConeGen, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
        Prod.smul_fst, Prod.smul_snd, Finset.sum_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero, Matrix.mulVec,
        dotProduct] at hfst ⊢
      rw [sum_mul_neg_single_one] at hfst
      have hnn : 0 ≤ (c (.inr (.inr (.inr r))) : ℝ) := (c (.inr (.inr (.inr r)))).property
      have hmul : ∑ t : Fin K, Rplus r t * pi t =
          ∑ t : Fin K, (c (.inr (.inl t)) : ℝ) * Rplus r t :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith

private def dualToAffine {m s : ℕ}
    (φ : Module.Dual ℝ (((Fin m → ℝ) × (Fin s → ℝ)) × ℝ)) : (Fin m → ℝ) × (Fin s → ℝ) × ℝ :=
  (fun i ↦ φ ((Pi.single i 1, 0), 0), fun r ↦ -φ ((0, Pi.single r 1), 0), -φ ((0, 0), 1))

private lemma dual_apply_one_eq_affineSlack {m s : ℕ}
    (φ : Module.Dual ℝ (((Fin m → ℝ) × (Fin s → ℝ)) × ℝ)) (p : (Fin m → ℝ) × (Fin s → ℝ)) :
    φ (p, 1) = affineSlack (dualToAffine φ) p := by
  have hdecomp : (p, (1 : ℝ)) =
      (∑ i : Fin m, p.1 i • (((Pi.single i 1, 0), (0 : ℝ)) : ((Fin m → ℝ) × (Fin s → ℝ)) × ℝ)) +
      (∑ r : Fin s, p.2 r • (((0, Pi.single r 1), (0 : ℝ)) : ((Fin m → ℝ) × (Fin s → ℝ)) × ℝ)) +
      (((0, 0), (1 : ℝ)) : ((Fin m → ℝ) × (Fin s → ℝ)) × ℝ) := by
    ext k
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero]
      exact (sum_mul_single_one p.1 k).symm
    · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
        Prod.smul_snd, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        mul_zero, Finset.sum_const_zero, zero_add, add_zero]
      exact (sum_mul_single_one p.2 k).symm
    · simp [Prod.snd_sum]
  conv_lhs => rw [hdecomp]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, affineSlack, dualToAffine, dotProduct]
  have h1 : ∑ i : Fin m, p.1 i * φ ((Pi.single i 1, 0), 0) =
      ∑ i : Fin m, φ ((Pi.single i 1, 0), 0) * p.1 i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : ∑ r : Fin s, p.2 r * φ ((0, Pi.single r 1), 0) =
      -(∑ r : Fin s, -φ ((0, Pi.single r 1), 0) * p.2 r) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring

private lemma exists_irredundant_affine {m s : ℕ} (P : Set ((Fin m → ℝ) × (Fin s → ℝ))) :
    ∀ (L : ℕ) (f : Fin L → (Fin m → ℝ) × (Fin s → ℝ) × ℝ),
      P = {p | ∀ l, 0 ≤ affineSlack (f l) p} →
      (∀ l, (f l).1 ∈ nonnegOrthant m ∧ (f l).2.1 ∈ nonnegOrthant s) →
      ∃ (L' : ℕ) (g : Fin L' → (Fin m → ℝ) × (Fin s → ℝ) × ℝ),
        P = {p | ∀ l, 0 ≤ affineSlack (g l) p} ∧
        (∀ l, (g l).1 ∈ nonnegOrthant m ∧ (g l).2.1 ∈ nonnegOrthant s) ∧
        (∀ l, ∃ q, affineSlack (g l) q < 0 ∧ ∀ l' ≠ l, 0 ≤ affineSlack (g l') q) := by
  classical
  intro L; induction L with
  | zero => intro f hP hnn; exact ⟨0, f, hP, hnn, fun l ↦ Fin.elim0 l⟩
  | succ L ih =>
    intro f hP hnn
    by_cases hred : ∃ idx : Fin (L + 1),
        P = {p | ∀ j : Fin L, 0 ≤ affineSlack (f (idx.succAbove j)) p}
    · obtain ⟨idx, hP'⟩ := hred
      exact ih (f ∘ idx.succAbove) hP' (fun j ↦ hnn (idx.succAbove j))
    · refine ⟨L + 1, f, hP, hnn, fun idx ↦ ?_⟩
      push Not at hred
      have hsub : P ⊆ {p | ∀ j : Fin L, 0 ≤ affineSlack (f (idx.succAbove j)) p} :=
        fun p hp j ↦ (hP ▸ hp) (idx.succAbove j)
      have hnot : ¬ ({p | ∀ j : Fin L, 0 ≤ affineSlack (f (idx.succAbove j)) p} ⊆ P) :=
        fun hsup ↦ hred idx (Set.Subset.antisymm hsub hsup)
      obtain ⟨q, hq_other, hq_notP⟩ := Set.not_subset.mp hnot
      have hq_all : ∀ l' ≠ idx, 0 ≤ affineSlack (f l') q := fun l' hl' ↦ by
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hl'; exact hq_other j
      refine ⟨q, ?_, hq_all⟩
      by_contra! hge
      exact hq_notP (hP.symm ▸ fun k ↦ (eq_or_ne k idx).elim (· ▸ hge) (hq_all k))

/-- Every nonempty polyhedral superset $P$ (`[NeZero n]`) admits an irredundant finite facet
half-space presentation with nonzero nonnegative normals and attained support intercepts. -/
theorem exists_facetPresentation_polyhedralPPS {n m s K : ℕ} [NeZero n]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    Nonempty (FacetPresentation (polyhedralPPS X Y Rminus Rplus)) := by
  classical
  let P := polyhedralPPS X Y Rminus Rplus
  let gen := polyConeGen X Y Rminus Rplus
  let C := PointedCone.hull ℝ (Set.range gen)
  obtain ⟨A, hA⟩ := Submodule.FG.cone_dualFG (C := C) (Submodule.fg_span (Set.finite_range gen))
  let eA := A.equivFin.symm
  let f₀ : Fin A.card → (Fin m → ℝ) × (Fin s → ℝ) × ℝ := fun l ↦ dualToAffine (eA l).val
  have hP₀ : P = {p | ∀ l, 0 ≤ affineSlack (f₀ l) p} := by
    ext p
    change p ∈ polyhedralPPS X Y Rminus Rplus ↔ _
    rw [mem_polyhedralPPS_iff_mem_cone]
    change (p, (1 : ℝ)) ∈ C ↔ _
    rw [← hA, PointedCone.mem_dual]
    simp only [Finset.mem_coe, Set.mem_ofPred_eq, LinearMap.id_apply]
    exact ⟨fun hp l ↦ (dual_apply_one_eq_affineSlack _ p).symm ▸ hp (eA l).property,
      fun hp φ hφ ↦ (dual_apply_one_eq_affineSlack φ p).symm ▸
        (by simpa [f₀] using hp (eA.symm ⟨φ, hφ⟩))⟩
  have hnn₀ : ∀ l, (f₀ l).1 ∈ nonnegOrthant m ∧ (f₀ l).2.1 ∈ nonnegOrthant s := by
    intro l
    have hφ : ∀ w ∈ C, 0 ≤ (eA l).val w := fun w hw ↦ by rw [← hA] at hw; exact hw (eA l).property
    refine ⟨mem_nonnegOrthant_iff.mpr fun i ↦ hφ (gen (.inr (.inr (.inl i))))
      (PointedCone.subset_hull (Set.mem_range_self _)),
      mem_nonnegOrthant_iff.mpr fun r ↦ ?_⟩
    have hval := hφ (gen (.inr (.inr (.inr r)))) (PointedCone.subset_hull (Set.mem_range_self _))
    have hneg : (gen (.inr (.inr (.inr r))) : ((Fin m → ℝ) × (Fin s → ℝ)) × ℝ) =
        -(((0, Pi.single r 1), (0 : ℝ)) : ((Fin m → ℝ) × (Fin s → ℝ)) × ℝ) := by
      ext <;> simp [gen, polyConeGen]
    rw [hneg, map_neg] at hval
    simpa [f₀, dualToAffine] using hval
  obtain ⟨L, g, hP, hnn, hirr⟩ := exists_irredundant_affine P A.card f₀ hP₀ hnn₀
  have hp₀ : (X 0, Y 0) ∈ P := mem_polyhedralPPS_observed X Y Rminus Rplus 0
  have hne_zero : ∀ l : Fin L, (g l).1 ≠ 0 ∨ (g l).2.1 ≠ 0 := fun l ↦ by
    by_contra! hboth
    have hp₀_ge : 0 ≤ affineSlack (g l) (X 0, Y 0) := by rw [hP] at hp₀; exact hp₀ l
    obtain ⟨q, hql, _⟩ := hirr l
    simp only [affineSlack, hboth.1, hboth.2, zero_dotProduct, sub_zero] at hp₀_ge hql; linarith
  have hisLeast : ∀ l : Fin L,
      IsLeast ((fun p : (Fin m → ℝ) × (Fin s → ℝ) ↦ (g l).1 ⬝ᵥ p.1 - (g l).2.1 ⬝ᵥ p.2) '' P)
        (g l).2.2 := fun l ↦ by
    let pint : (Fin m → ℝ) × (Fin s → ℝ) := (X 0 + onesVec m, Y 0 - onesVec s)
    have hpint : ∀ k, 0 < affineSlack (g k) pint := fun k ↦ by
      have hk0 : 0 ≤ affineSlack (g k) (X 0, Y 0) := by rw [hP] at hp₀; exact hp₀ k
      have hksum := normal_ones_sum_pos (hnn k).1 (hnn k).2 (hne_zero k)
      have hexp : affineSlack (g k) pint =
          affineSlack (g k) (X 0, Y 0) + ((g k).1 ⬝ᵥ onesVec m + (g k).2.1 ⬝ᵥ onesVec s) := by
        simp only [pint, affineSlack, dotProduct_add, dotProduct_sub]; ring
      linarith
    obtain ⟨q, hql, hqother⟩ := hirr l
    obtain ⟨z, hzl, hzother⟩ := exists_segment_active_and_strict_other g hpint l hql hqother
    have hzP : z ∈ P := by
      rw [hP]; intro k
      exact (eq_or_ne k l).elim (fun h ↦ h ▸ hzl.ge) fun hne' ↦ (hzother k hne').le
    refine ⟨⟨z, hzP, by simp only [affineSlack] at hzl; linarith⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩; rw [hP] at hp; have hp' := hp l; simp only [affineSlack] at hp'; linarith
  exact ⟨⟨L, fun l ↦ (g l).1, fun l ↦ (g l).2.1, fun l ↦ (g l).2.2,
    hP, hnn, hne_zero, hisLeast, hirr⟩⟩

/-- Canonical choice of an irredundant facet presentation for the polyhedral superset $P$. -/
noncomputable def polyhedralFacets {n m s K : ℕ} [NeZero n]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    FacetPresentation (polyhedralPPS X Y Rminus Rplus) :=
  (exists_facetPresentation_polyhedralPPS X Y Rminus Rplus).some

/-- Half-space equality for `polyhedralFacets`. -/
theorem polyhedralFacets_eq_setOf {n m s K : ℕ} [NeZero n]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    polyhedralPPS X Y Rminus Rplus =
      {p | ∀ l, (polyhedralFacets X Y Rminus Rplus).inputNormal l ⬝ᵥ p.1 -
        (polyhedralFacets X Y Rminus Rplus).outputNormal l ⬝ᵥ p.2 -
        (polyhedralFacets X Y Rminus Rplus).intercept l ≥ 0} :=
  (polyhedralFacets X Y Rminus Rplus).eq_setOf

/-- The polyhedral superset $P$ (`[NeZero n]`) is a convex polyhedron in the sense of
`TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_polyhedralPPS {n m s K : ℕ} [NeZero n]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    TauCeti.IsConvexPolyhedron (polyhedralPPS X Y Rminus Rplus) := by
  let F := polyhedralFacets X Y Rminus Rplus
  let lin : Fin F.numFacets → ((Fin m → ℝ) × (Fin s → ℝ) →L[ℝ] ℝ) := fun l ↦
    let L₀ : (Fin m → ℝ) × (Fin s → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ F.outputNormal l ⬝ᵥ p.2 - F.inputNormal l ⬝ᵥ p.1
        map_add' := fun p q ↦ by
          simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
        map_smul' := fun c p ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
          ring }
    ⟨L₀, L₀.continuous_of_finiteDimensional⟩
  let aff : Fin F.numFacets → ((Fin m → ℝ) × (Fin s → ℝ) →ᴬ[ℝ] ℝ) := fun l ↦
    ContinuousAffineMap.const ℝ _ (F.intercept l) + (lin l).toContinuousAffineMap
  have heq : polyhedralPPS X Y Rminus Rplus = {p | ∀ l, aff l p ≤ 0} := by
    ext p
    rw [F.mem_iff]
    refine forall_congr' fun l ↦ ?_
    have hval : aff l p =
        F.intercept l + (F.outputNormal l ⬝ᵥ p.2 - F.inputNormal l ⬝ᵥ p.1) := rfl
    rw [hval]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall aff

/-- Every facet of `polyhedralPPS` admits a point in $P$ where that facet inequality is active
and all other facet inequalities are strictly positive. -/
theorem FacetPresentation.exists_mem_active_and_strict_other_polyhedralPPS {n m s K : ℕ}
    [NeZero n] {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (F : FacetPresentation (polyhedralPPS X Y Rminus Rplus)) (l : Fin F.numFacets) :
    ∃ z ∈ polyhedralPPS X Y Rminus Rplus,
      F.inputNormal l ⬝ᵥ z.1 - F.outputNormal l ⬝ᵥ z.2 - F.intercept l = 0 ∧
      ∀ l' ≠ l, F.inputNormal l' ⬝ᵥ z.1 - F.outputNormal l' ⬝ᵥ z.2 - F.intercept l' > 0 :=
  F.exists_mem_active_and_strict_other (polyhedralPPS_nonempty X Y Rminus Rplus) l

/-- Representation of $T_{\mathrm{VRS\text{-}TO}}$ as the intersection of the facet half-spaces of
$P$ with $\mathbb{R}^m_+ \times \bar{\mathbb{R}}^s_+$. -/
theorem vrsTradeOffPPS_eq_facet_inter {n m s K : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (F : FacetPresentation (polyhedralPPS X Y Rminus Rplus)) :
    vrsTradeOffPPS X Y Rminus Rplus =
      {p | ∀ l, F.inputNormal l ⬝ᵥ p.1 - F.outputNormal l ⬝ᵥ p.2 - F.intercept l ≥ 0} ∩
        (nonnegOrthant m ×ˢ nonnegNonzero s) := by
  ext p; simp [F.mem_iff]

/-! ### Weak/strong frontier characterizations via facet normals -/

private lemma exists_pos_step_below_fin {L : ℕ} {g c : Fin L → ℝ}
    (hg : ∀ l, 0 < g l) (hc : ∀ l, 0 ≤ c l) :
    ∃ δ > 0, ∀ l, δ * c l < g l := by
  by_cases hL : 0 < L
  · have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    let δ : ℝ := Finset.univ.inf' hne fun l ↦ g l / (c l + 1)
    have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun l _ ↦ div_pos (hg l) (by linarith [hc l])
    refine ⟨δ, hδ, fun l ↦ ?_⟩
    have hmul : δ * (c l + 1) ≤ g l :=
      (le_div_iff₀ (by linarith [hc l])).mp (Finset.inf'_le _ (Finset.mem_univ l))
    linarith
  · exact ⟨1, zero_lt_one, fun l ↦ Fin.elim0 (Nat.eq_zero_of_not_pos hL ▸ l)⟩

private lemma onesVec_step_strictLt {m s : ℕ} (p : (Fin m → ℝ) × (Fin s → ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    InputOutputStrictLt (p.1 - δ • onesVec m, p.2 + δ • onesVec s) p :=
  inputOutputStrictLt_iff.mpr
    ⟨fun i ↦ by simp only [Pi.sub_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
                linarith,
     fun r ↦ by simp only [Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
                linarith⟩

private lemma onesVec_slack_sub {m s : ℕ} {P : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    (F : FacetPresentation P) (p : (Fin m → ℝ) × (Fin s → ℝ)) (δ : ℝ) (l : Fin F.numFacets) :
    F.inputNormal l ⬝ᵥ (p.1 - δ • onesVec m) -
      F.outputNormal l ⬝ᵥ (p.2 + δ • onesVec s) - F.intercept l =
      (F.inputNormal l ⬝ᵥ p.1 - F.outputNormal l ⬝ᵥ p.2 - F.intercept l) -
        δ * (F.inputNormal l ⬝ᵥ onesVec m + F.outputNormal l ⬝ᵥ onesVec s) := by
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

/-- A point $p$ lies in $\partial^w(P)$ iff $p \in P$ and at least one facet inequality is active
at $p$. -/
theorem FacetPresentation.mem_weakEffFrontier_iff {m s : ℕ}
    {P : Set ((Fin m → ℝ) × (Fin s → ℝ))} (F : FacetPresentation P)
    {p : (Fin m → ℝ) × (Fin s → ℝ)} :
    p ∈ weakEffFrontier P ↔
      p ∈ P ∧ ∃ l, F.inputNormal l ⬝ᵥ p.1 - F.outputNormal l ⬝ᵥ p.2 - F.intercept l = 0 := by
  rw [Papers.arxiv_2605_05860.mem_weakEffFrontier_iff]
  constructor
  · rintro ⟨hpP, hweak⟩
    refine ⟨hpP, ?_⟩
    by_contra! hall_ne
    have hall_pos : ∀ l, 0 < F.inputNormal l ⬝ᵥ p.1 - F.outputNormal l ⬝ᵥ p.2 - F.intercept l :=
      fun l ↦ lt_of_le_of_ne (F.eval_nonneg hpP l) (hall_ne l).symm
    obtain ⟨δ, hδ, hstep⟩ := exists_pos_step_below_fin hall_pos (fun l ↦ (F.normal_sum_pos l).le)
    refine hweak (p.1 - δ • onesVec m, p.2 + δ • onesVec s) (onesVec_step_strictLt p hδ) ?_
    rw [F.mem_iff]; intro l; rw [onesVec_slack_sub]; linarith [hstep l]
  · rintro ⟨hpP, l, hl0⟩
    refine ⟨hpP, fun p' hlt hp'P ↦ ?_⟩
    obtain ⟨hlt₁, hlt₂⟩ := inputOutputStrictLt_iff.mp hlt
    let εx : Fin m → ℝ := p.1 - p'.1
    let εy : Fin s → ℝ := p'.2 - p.2
    have hεx : εx ∈ posOrthant m := mem_posOrthant_iff.mpr fun i ↦ sub_pos.mpr (hlt₁ i)
    have hεy : εy ∈ posOrthant s := mem_posOrthant_iff.mpr fun r ↦ sub_pos.mpr (hlt₂ r)
    have hnn := F.normal_nonneg l
    have hpos_dot : 0 < F.inputNormal l ⬝ᵥ εx + F.outputNormal l ⬝ᵥ εy := by
      rcases F.normal_ne_zero l with hv | hu
      · exact add_pos_of_pos_of_nonneg
          (dotProduct_pos_of_mem_nonnegNonzero_mem_posOrthant
            (mem_nonnegNonzero_iff.mpr ⟨mem_nonnegOrthant_iff.mp hnn.1, hv⟩) hεx)
          (dotProduct_nonneg_of_mem_nonnegOrthant hnn.2 (posOrthant_subset_nonnegOrthant s hεy))
      · exact add_pos_of_nonneg_of_pos
          (dotProduct_nonneg_of_mem_nonnegOrthant hnn.1 (posOrthant_subset_nonnegOrthant m hεx))
          (dotProduct_pos_of_mem_nonnegNonzero_mem_posOrthant
            (mem_nonnegNonzero_iff.mpr ⟨mem_nonnegOrthant_iff.mp hnn.2, hu⟩) hεy)
    have hp'ge := F.eval_nonneg hp'P l
    have hexp : F.inputNormal l ⬝ᵥ p'.1 - F.outputNormal l ⬝ᵥ p'.2 - F.intercept l =
        (F.inputNormal l ⬝ᵥ p.1 - F.outputNormal l ⬝ᵥ p.2 - F.intercept l) -
          (F.inputNormal l ⬝ᵥ εx + F.outputNormal l ⬝ᵥ εy) := by
      simp only [εx, εy, dotProduct_sub]; ring
    linarith

/-- For a nonempty polyhedron $P \subseteq \mathbb{R}^m \times \mathbb{R}^s$ with $m + s > 0$ and
facet presentation `F`, $\partial^s(P) = \partial^w(P)$ if and only if every facet normal pair
$(v^l, u^l)$ is strictly positive. -/
theorem FacetPresentation.strongEffFrontier_eq_weakEffFrontier_iff_normals_pos {m s : ℕ}
    (hms : 0 < m + s) {P : Set ((Fin m → ℝ) × (Fin s → ℝ))} (F : FacetPresentation P)
    (hne : P.Nonempty) :
    strongEffFrontier P = weakEffFrontier P ↔
      ∀ l, F.inputNormal l ∈ posOrthant m ∧ F.outputNormal l ∈ posOrthant s := by
  classical
  constructor
  · intro hFront l
    obtain ⟨z, hzP, hzl, hzother⟩ := F.exists_mem_active_and_strict_other hne l
    have hzS : z ∈ strongEffFrontier P := hFront ▸ F.mem_weakEffFrontier_iff.mpr ⟨hzP, l, hzl⟩
    let g : Fin F.numFacets → ℝ := fun k ↦
      if k = l then 1 else F.inputNormal k ⬝ᵥ z.1 - F.outputNormal k ⬝ᵥ z.2 - F.intercept k
    have hg : ∀ k, 0 < g k := fun k ↦ by
      dsimp only [g]; split_ifs with hkl
      · exact zero_lt_one
      · exact hzother k hkl
    have hnn := F.normal_nonneg l
    refine ⟨mem_posOrthant_iff.mpr fun i ↦ ?_, mem_posOrthant_iff.mpr fun r ↦ ?_⟩
    · rcases eq_or_lt_of_le (mem_nonnegOrthant_iff.mp hnn.1 i) with hvi0 | hvi_pos
      · exfalso
        obtain ⟨δ, hδ, hstep⟩ :=
          exists_pos_step_below_fin hg (fun k ↦ mem_nonnegOrthant_iff.mp (F.normal_nonneg k).1 i)
        let z' : (Fin m → ℝ) × (Fin s → ℝ) := (z.1 - δ • Pi.single i 1, z.2)
        have hle : InputOutputLe z' z := inputOutputLe_iff.mpr ⟨fun i' ↦ by
          rcases eq_or_ne i' i with rfl | hne_i
          · simp [z', hδ.le]
          · simp [z', hne_i], le_rfl⟩
        have hne_z : z' ≠ z := fun heq ↦ by
          have hi := congrArg (fun w : (Fin m → ℝ) × (Fin s → ℝ) ↦ w.1 i) heq
          simp only [z', Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hi
          linarith
        refine (mem_strongEffFrontier_iff.mp hzS).2 z' hle hne_z (F.mem_iff.mpr fun k ↦ ?_)
        have hlin : F.inputNormal k ⬝ᵥ z'.1 - F.outputNormal k ⬝ᵥ z'.2 - F.intercept k =
            (F.inputNormal k ⬝ᵥ z.1 - F.outputNormal k ⬝ᵥ z.2 - F.intercept k) -
              δ * F.inputNormal k i := by
          simp only [z', dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
          ring
        rw [hlin]
        rcases eq_or_ne k l with rfl | hkl
        · rw [hzl, ← hvi0]; simp
        · have hsk : δ * F.inputNormal k i <
              F.inputNormal k ⬝ᵥ z.1 - F.outputNormal k ⬝ᵥ z.2 - F.intercept k := by
            simpa [g, hkl] using hstep k
          linarith
      · exact hvi_pos
    · rcases eq_or_lt_of_le (mem_nonnegOrthant_iff.mp hnn.2 r) with hur0 | hur_pos
      · exfalso
        obtain ⟨δ, hδ, hstep⟩ :=
          exists_pos_step_below_fin hg (fun k ↦ mem_nonnegOrthant_iff.mp (F.normal_nonneg k).2 r)
        let z' : (Fin m → ℝ) × (Fin s → ℝ) := (z.1, z.2 + δ • Pi.single r 1)
        have hle : InputOutputLe z' z := inputOutputLe_iff.mpr ⟨le_rfl, fun r' ↦ by
          rcases eq_or_ne r' r with rfl | hne_r
          · simp [z', hδ.le]
          · simp [z', hne_r]⟩
        have hne_z : z' ≠ z := fun heq ↦ by
          have hr := congrArg (fun w : (Fin m → ℝ) × (Fin s → ℝ) ↦ w.2 r) heq
          simp only [z', Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hr
          linarith
        refine (mem_strongEffFrontier_iff.mp hzS).2 z' hle hne_z (F.mem_iff.mpr fun k ↦ ?_)
        have hlin : F.inputNormal k ⬝ᵥ z'.1 - F.outputNormal k ⬝ᵥ z'.2 - F.intercept k =
            (F.inputNormal k ⬝ᵥ z.1 - F.outputNormal k ⬝ᵥ z.2 - F.intercept k) -
              δ * F.outputNormal k r := by
          simp only [z', dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
          ring
        rw [hlin]
        rcases eq_or_ne k l with rfl | hkl
        · rw [hzl, ← hur0]; simp
        · have hsk : δ * F.outputNormal k r <
              F.inputNormal k ⬝ᵥ z.1 - F.outputNormal k ⬝ᵥ z.2 - F.intercept k := by
            simpa [g, hkl] using hstep k
          linarith
      · exact hur_pos
  · intro hpos
    refine Set.Subset.antisymm (strongEffFrontier_subset_weakEffFrontier_of_pos hms P)
      fun p hpW ↦ ?_
    obtain ⟨hpP, l, hl0⟩ := F.mem_weakEffFrontier_iff.mp hpW
    refine mem_strongEffFrontier_iff.mpr ⟨hpP, fun p' hle hne_p hp'P ↦ ?_⟩
    obtain ⟨hle₁, hle₂⟩ := inputOutputLe_iff.mp hle
    let εx : Fin m → ℝ := p.1 - p'.1
    let εy : Fin s → ℝ := p'.2 - p.2
    have hεx0 : εx ∈ nonnegOrthant m := mem_nonnegOrthant_iff.mpr fun i ↦ sub_nonneg.mpr (hle₁ i)
    have hεy0 : εy ∈ nonnegOrthant s := mem_nonnegOrthant_iff.mpr fun r ↦ sub_nonneg.mpr (hle₂ r)
    have hor : εx ≠ 0 ∨ εy ≠ 0 := by
      by_contra! hboth
      refine hne_p (Prod.ext (funext fun i ↦ ?_) (funext fun r ↦ ?_))
      · have hi := congrFun hboth.1 i; simp only [εx, Pi.sub_apply, Pi.zero_apply] at hi; linarith
      · have hr := congrFun hboth.2 r; simp only [εy, Pi.sub_apply, Pi.zero_apply] at hr; linarith
    have hpos_dot : 0 < F.inputNormal l ⬝ᵥ εx + F.outputNormal l ⬝ᵥ εy := by
      rcases hor with hxne | hyne
      · exact add_pos_of_pos_of_nonneg
          (dotProduct_pos_of_mem_posOrthant_mem_nonnegNonzero (hpos l).1
            (mem_nonnegNonzero_iff.mpr ⟨mem_nonnegOrthant_iff.mp hεx0, hxne⟩))
          (dotProduct_nonneg_of_mem_nonnegOrthant
            (posOrthant_subset_nonnegOrthant s (hpos l).2) hεy0)
      · exact add_pos_of_nonneg_of_pos
          (dotProduct_nonneg_of_mem_nonnegOrthant
            (posOrthant_subset_nonnegOrthant m (hpos l).1) hεx0)
          (dotProduct_pos_of_mem_posOrthant_mem_nonnegNonzero (hpos l).2
            (mem_nonnegNonzero_iff.mpr ⟨mem_nonnegOrthant_iff.mp hεy0, hyne⟩))
    have hp'ge := F.eval_nonneg hp'P l
    have hexp : F.inputNormal l ⬝ᵥ p'.1 - F.outputNormal l ⬝ᵥ p'.2 - F.intercept l =
        (F.inputNormal l ⬝ᵥ p.1 - F.outputNormal l ⬝ᵥ p.2 - F.intercept l) -
          (F.inputNormal l ⬝ᵥ εx + F.outputNormal l ⬝ᵥ εy) := by
      simp only [εx, εy, dotProduct_sub]; ring
    linarith

/-- For the polyhedral superset $P$ (`[NeZero m]`, `[NeZero s]`, `[NeZero n]`) with facet
presentation `F`, $\partial^s(P) = \partial^w(P)$ if and only if every facet normal $(v^l, u^l)$
belongs to $\mathbb{R}^m_{++} \times \mathbb{R}^s_{++}$. -/
theorem strongEffFrontier_eq_weakEffFrontier_iff_normals_pos {n m s K : ℕ}
    [NeZero m] [NeZero s] [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (F : FacetPresentation (polyhedralPPS X Y Rminus Rplus)) :
    strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
        weakEffFrontier (polyhedralPPS X Y Rminus Rplus) ↔
      ∀ l, F.inputNormal l ∈ posOrthant m ∧ F.outputNormal l ∈ posOrthant s :=
  F.strongEffFrontier_eq_weakEffFrontier_iff_normals_pos
    (add_pos (NeZero.pos m) (NeZero.pos s)) (polyhedralPPS_nonempty X Y Rminus Rplus)

/-- Under $\partial^s(P) = \partial^w(P)$, a point $p \in T_{\mathrm{VRS\text{-}TO}}$ belongs to
$\partial^s(T_{\mathrm{VRS\text{-}TO}})$ if and only if at least one facet inequality of $P$ is
active at $p$. -/
theorem mem_strongEffFrontier_vrsTradeOffPPS_iff {n m s K : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (F : FacetPresentation (polyhedralPPS X Y Rminus Rplus))
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {p : (Fin m → ℝ) × (Fin s → ℝ)}
    (hp : p ∈ vrsTradeOffPPS X Y Rminus Rplus) :
    p ∈ strongEffFrontier (vrsTradeOffPPS X Y Rminus Rplus) ↔
      ∃ l, F.inputNormal l ⬝ᵥ p.1 - F.outputNormal l ⬝ᵥ p.2 - F.intercept l = 0 := by
  obtain ⟨hpP, hpx, hpy⟩ := mem_vrsTradeOffPPS_iff.mp hp
  obtain ⟨hpy0, r₀, hr₀⟩ := mem_nonnegNonzero_iff_exists_pos.mp hpy
  rw [mem_strongEffFrontier_iff]
  constructor
  · intro hpS
    by_contra! hall_ne
    have hall_pos : ∀ l, 0 < F.inputNormal l ⬝ᵥ p.1 - F.outputNormal l ⬝ᵥ p.2 - F.intercept l :=
      fun l ↦ lt_of_le_of_ne (F.eval_nonneg hpP l) (hall_ne l).symm
    obtain ⟨δ, hδ, hstep⟩ := exists_pos_step_below_fin hall_pos fun l ↦
      dotProduct_nonneg_of_mem_nonnegOrthant (F.normal_nonneg l).2 (onesVec_mem_nonnegOrthant s)
    let p' : (Fin m → ℝ) × (Fin s → ℝ) := (p.1, p.2 + δ • onesVec s)
    have hle : InputOutputLe p' p := inputOutputLe_iff.mpr ⟨le_rfl, fun r ↦ by
      simp only [p', Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one]; linarith⟩
    have hne_p : p' ≠ p := fun heq ↦ by
      have hr := congrArg (fun w : (Fin m → ℝ) × (Fin s → ℝ) ↦ w.2 r₀) heq
      simp only [p', Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one] at hr
      linarith
    have hp'P : p' ∈ polyhedralPPS X Y Rminus Rplus := F.mem_iff.mpr fun l ↦ by
      have hlin : F.inputNormal l ⬝ᵥ p'.1 - F.outputNormal l ⬝ᵥ p'.2 - F.intercept l =
          (F.inputNormal l ⬝ᵥ p.1 - F.outputNormal l ⬝ᵥ p.2 - F.intercept l) -
            δ * (F.outputNormal l ⬝ᵥ onesVec s) := by
        simp only [p', dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      linarith [hstep l]
    have hp'y : p'.2 ∈ nonnegNonzero s := mem_nonnegNonzero_iff_exists_pos.mpr
      ⟨fun r ↦ add_nonneg (hpy0 r) (mul_nonneg hδ.le (by rw [onesVec_apply]; exact zero_le_one)),
        r₀, add_pos hr₀ (mul_pos hδ (by rw [onesVec_apply]; exact zero_lt_one))⟩
    exact hpS.2 p' hle hne_p (mem_vrsTradeOffPPS_iff.mpr ⟨hp'P, hpx, hp'y⟩)
  · rintro ⟨l, hl0⟩
    have hpSP : p ∈ strongEffFrontier (polyhedralPPS X Y Rminus Rplus) :=
      hFront ▸ F.mem_weakEffFrontier_iff.mpr ⟨hpP, l, hl0⟩
    have hpSP' := mem_strongEffFrontier_iff.mp hpSP
    exact ⟨mem_vrsTradeOffPPS_iff.mpr ⟨hpP, hpx, hpy⟩,
      fun p' hle hne_p hp'T ↦ hpSP'.2 p' hle hne_p (mem_vrsTradeOffPPS_iff.mp hp'T).1⟩

/-- Under $\partial^s(P) = \partial^w(P)$ (`[NeZero n]`), the strongly efficient frontier of
$T_{\mathrm{VRS\text{-}TO}}$ equals
$\partial^s(P) \cap (\mathbb{R}^m_+ \times \bar{\mathbb{R}}^s_+)$. -/
theorem strongEffFrontier_vrsTradeOffPPS_eq_inter {n m s K : ℕ} [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus)) :
    strongEffFrontier (vrsTradeOffPPS X Y Rminus Rplus) =
      strongEffFrontier (polyhedralPPS X Y Rminus Rplus) ∩
        (nonnegOrthant m ×ˢ nonnegNonzero s) := by
  let F := polyhedralFacets X Y Rminus Rplus
  ext p
  constructor
  · intro hpS
    have hpS_mem := (mem_strongEffFrontier_iff.mp hpS).1
    obtain ⟨l, hl0⟩ := (mem_strongEffFrontier_vrsTradeOffPPS_iff F hFront hpS_mem).mp hpS
    have hpT := mem_vrsTradeOffPPS_iff.mp hpS_mem
    exact ⟨hFront ▸ F.mem_weakEffFrontier_iff.mpr ⟨hpT.1, l, hl0⟩, hpT.2.1, hpT.2.2⟩
  · rintro ⟨hpSP, hpx, hpy⟩
    have hpSP' := mem_strongEffFrontier_iff.mp hpSP
    exact mem_strongEffFrontier_iff.mpr ⟨mem_vrsTradeOffPPS_iff.mpr ⟨hpSP'.1, hpx, hpy⟩,
      fun p' hle hne_p hp'T ↦ hpSP'.2 p' hle hne_p (mem_vrsTradeOffPPS_iff.mp hp'T).1⟩

/-- Under $\partial^s(P) = \partial^w(P)$, a point $p \in T_{\mathrm{VRS\text{-}TO}}$ belongs to
$\partial^w(T_{\mathrm{VRS\text{-}TO}}) \setminus \partial^s(T_{\mathrm{VRS\text{-}TO}})$ if and
only if at least one input coordinate of $p$ is zero and every facet inequality of $P$ is
strictly positive at $p$. -/
theorem mem_weakEffFrontier_sdiff_strongEffFrontier_iff {n m s K : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (F : FacetPresentation (polyhedralPPS X Y Rminus Rplus))
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {p : (Fin m → ℝ) × (Fin s → ℝ)}
    (hp : p ∈ vrsTradeOffPPS X Y Rminus Rplus) :
    p ∈ weakEffFrontier (vrsTradeOffPPS X Y Rminus Rplus) \
        strongEffFrontier (vrsTradeOffPPS X Y Rminus Rplus) ↔
      (∃ i, p.1 i = 0) ∧
        (∀ l, F.inputNormal l ⬝ᵥ p.1 - F.outputNormal l ⬝ᵥ p.2 - F.intercept l > 0) := by
  obtain ⟨hpP, hpx, hpy⟩ := mem_vrsTradeOffPPS_iff.mp hp
  obtain ⟨hpy0, r₀, hr₀⟩ := mem_nonnegNonzero_iff_exists_pos.mp hpy
  constructor
  · rintro ⟨hpW, hpnotS⟩
    have hpW' := Papers.arxiv_2605_05860.mem_weakEffFrontier_iff.mp hpW
    have hnot_zero : ¬ ∃ l, F.inputNormal l ⬝ᵥ p.1 - F.outputNormal l ⬝ᵥ p.2 - F.intercept l = 0 :=
      fun hex ↦ hpnotS ((mem_strongEffFrontier_vrsTradeOffPPS_iff F hFront hp).mpr hex)
    push Not at hnot_zero
    have hall_pos : ∀ l, F.inputNormal l ⬝ᵥ p.1 - F.outputNormal l ⬝ᵥ p.2 - F.intercept l > 0 :=
      fun l ↦ lt_of_le_of_ne (F.eval_nonneg hpP l) (hnot_zero l).symm
    refine ⟨?_, hall_pos⟩
    by_contra! hall_xne
    have hall_xpos : ∀ i, 0 < p.1 i :=
      fun i ↦ lt_of_le_of_ne (mem_nonnegOrthant_iff.mp hpx i) (hall_xne i).symm
    obtain ⟨δ₁, hδ₁, hstep₁⟩ := exists_pos_step_below_fin hall_xpos (fun _ ↦ zero_le_one)
    obtain ⟨δ₂, hδ₂, hstep₂⟩ := exists_pos_step_below_fin hall_pos
      (fun l ↦ (F.normal_sum_pos l).le)
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    let p' : (Fin m → ℝ) × (Fin s → ℝ) := (p.1 - δ • onesVec m, p.2 + δ • onesVec s)
    have hp'x : p'.1 ∈ nonnegOrthant m := mem_nonnegOrthant_iff.mpr fun i ↦ by
      have hi := hstep₁ i
      have hle₁ : δ ≤ δ₁ := min_le_left δ₁ δ₂
      simp only [p', Pi.sub_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one] at hi ⊢
      linarith
    have hp'y : p'.2 ∈ nonnegNonzero s := mem_nonnegNonzero_iff_exists_pos.mpr
      ⟨fun r ↦ add_nonneg (hpy0 r) (mul_nonneg hδ.le (by rw [onesVec_apply]; exact zero_le_one)),
        r₀, add_pos hr₀ (mul_pos hδ (by rw [onesVec_apply]; exact zero_lt_one))⟩
    have hp'P : p' ∈ polyhedralPPS X Y Rminus Rplus := F.mem_iff.mpr fun l ↦ by
      have hmul : δ * (F.inputNormal l ⬝ᵥ onesVec m + F.outputNormal l ⬝ᵥ onesVec s) ≤
          δ₂ * (F.inputNormal l ⬝ᵥ onesVec m + F.outputNormal l ⬝ᵥ onesVec s) :=
        mul_le_mul_of_nonneg_right (min_le_right δ₁ δ₂) (F.normal_sum_pos l).le
      have hlin := onesVec_slack_sub F p δ l
      dsimp only [p']
      linarith [hstep₂ l]
    exact hpW'.2 p' (onesVec_step_strictLt p hδ) (mem_vrsTradeOffPPS_iff.mpr ⟨hp'P, hp'x, hp'y⟩)
  · rintro ⟨⟨i₀, hi₀⟩, hall_pos⟩
    refine ⟨Papers.arxiv_2605_05860.mem_weakEffFrontier_iff.mpr ⟨hp, fun p' hlt hp'T ↦ ?_⟩,
      fun hpS ↦ ?_⟩
    · have hlt_i₀ : p'.1 i₀ < p.1 i₀ := (inputOutputStrictLt_iff.mp hlt).1 i₀
      have hnn_i₀ : 0 ≤ p'.1 i₀ :=
        mem_nonnegOrthant_iff.mp (mem_vrsTradeOffPPS_iff.mp hp'T).2.1 i₀
      linarith
    · obtain ⟨l, hl0⟩ := (mem_strongEffFrontier_vrsTradeOffPPS_iff F hFront hp).mp hpS
      exact (hall_pos l).ne' hl0

end Papers.arxiv_2605_05860

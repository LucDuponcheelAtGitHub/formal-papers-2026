module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Gripaios, "Millicharged particles and
   the degree-3 Prouhet-Tarry-Escott problem", arXiv:2610.26092 (v2),
   https://arxiv.org/abs/2610.26092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.ProjectiveZariski
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Projectivization
public import Papers.arxiv_2610_26092.Fibration

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Section 3: Complete Point Classification and Cone Base Cubics

This module formalizes Section 3, the point-stratum classification from Sections 1–2, and the
cone-base cubic varieties $V(\sum v_i, \sum v_i^3)$ (`m = 4` Clebsch three-line union and
`m ≥ 5` rational parameterization of `[Allanach:2019gwp]`) of Ben Gripaios, *Millicharged
particles and the degree-3 Prouhet-Tarry-Escott problem* (`arXiv:2610.26092v2`), under standard
Lean axioms. Euclidean and projective Zariski density of rational points (Footnote 5 and line 277)
are formalized in `Papers.«arxiv-2610.26092».Density`.

## Main declarations

* `Papers.«arxiv-2610.26092».isPTEUV_zero_v_iff`, `Papers.«arxiv-2610.26092».vSupport`,
  `Papers.«arxiv-2610.26092».isDegreeThreePTE_restrict_support`,
  `Papers.«arxiv-2610.26092».exists_isPTEUV_lift_support`,
  `Papers.«arxiv-2610.26092».degenerate_fiber_reduction`,
  `Papers.«arxiv-2610.26092».isPTEUV_classification_from_section`,
  `Papers.«arxiv-2610.26092».isPTEUV_smul_of_sum_cube_zero`,
  `Papers.«arxiv-2610.26092».mem_affineOrbitPointSet_strata`: complete 4-stratum classification.
* `Papers.«arxiv-2610.26092».coneBasePointSet`,
  `Papers.«arxiv-2610.26092».coneBasePointSet_four_eq_union`,
  `Papers.«arxiv-2610.26092».not_isIrreducible_coneBasePointSet_four`: $m = 4$ Clebsch cubic.
* `Papers.«arxiv-2610.26092».allanachM1`, `Papers.«arxiv-2610.26092».allanachM2`,
  `Papers.«arxiv-2610.26092».allanachParam`, `Papers.«arxiv-2610.26092».allanachSplit1`,
  `Papers.«arxiv-2610.26092».allanachSplit2`: $m \ge 5$ rational parameterization of
  $V(\sum v_i, \sum v_i^3)$.

## Source correspondence

* `millicharge.tex` (`arXiv:2610.26092v2`), Footnote 5
  (line 246), lines 275–277, lines 298–302, lines 318–323, and Section 3 (lines 325–345).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_26092

open MvPolynomial AlgebraicGeometry
open scoped LinearAlgebra.Projectivization

/-! ### 1. Complete 4-stratum classification of rational points on $X_m$ -/

section FourStrata

/-- Stratum 1 ($v = 0$): `IsPTEUV u 0` holds iff $\sum_i u_i = 0$. -/
theorem isPTEUV_zero_v_iff {R : Type*} [CommRing R] {m : ℕ} (u : Fin m → R) :
    IsPTEUV u 0 ↔ ∑ i : Fin m, u i = 0 := by
  simp [isPTEUV_iff]

/-- Any projective-point representative in Stratum 1 ($u \ne 0$, $v = 0$) requires $m \ge 2$. -/
theorem two_le_of_isPTEUV_zero_v {K : Type*} [Field K] {m : ℕ}
    {u : Fin m → K} (hu0 : u ≠ 0) (huv : IsPTEUV u 0) : 2 ≤ m := by
  have hu_sum : ∑ i : Fin m, u i = 0 := (isPTEUV_zero_v_iff u).mp huv
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0
  have := i₀.2
  by_contra hm_lt
  obtain rfl : m = 1 := by omega
  exact hi₀ (by simpa [Fin.eq_zero i₀] using hu_sum)

/-- Support $\{i \in \mathrm{Fin}\, m \mid v_i \ne 0\}$ of the $v$-coordinates. -/
noncomputable def vSupport {K : Type*} [Zero K] {m : ℕ} (v : Fin m → K) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun i ↦ v i ≠ 0) (Classical.decPred _) Finset.univ

/-- Unapplied definition of `vSupport`. -/
theorem vSupport_def {K : Type*} [Zero K] {m : ℕ} (v : Fin m → K) :
    vSupport v =
      @Finset.filter (Fin m) (fun i ↦ v i ≠ 0) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_vSupport_iff {K : Type*} [Zero K] {m : ℕ} {v : Fin m → K} {i : Fin m} :
    i ∈ vSupport v ↔ v i ≠ 0 := by
  classical
  simp [vSupport]

/-- If $v \ne 0$ and $\sum_i v_i = 0$, then at least two coordinates of $v$ are nonzero. -/
theorem two_le_card_vSupport {R : Type*} [CommRing R] {m : ℕ} {v : Fin m → R}
    (hv_sum : ∑ i : Fin m, v i = 0) (hv_ne : v ≠ 0) : 2 ≤ (vSupport v).card := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have h1 : 1 ≤ (vSupport v).card :=
    Finset.card_pos.mpr ⟨i₀, mem_vSupport_iff.mpr hi₀⟩
  by_contra hlt
  have hcard1 : (vSupport v).card = 1 := by omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
  have hj_mem : j ∈ vSupport v := by rw [hj]; exact Finset.mem_singleton_self j
  have hv_sum_supp : ∑ i ∈ vSupport v, v i = ∑ i : Fin m, v i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      by_contra hne
      exact hi (mem_vSupport_iff.mpr hne)
  rw [hj, Finset.sum_singleton] at hv_sum_supp
  exact (mem_vSupport_iff.mp hj_mem) (hv_sum_supp.trans hv_sum)

/-- Stratum 2 restriction: if `IsPTEUV u v`, restricting $(x, y) = (u + v, u - v)$ to
`vSupport v` yields a smaller degree-3 PTE solution of size `(vSupport v).card`. -/
theorem isDegreeThreePTE_restrict_support {K : Type*} [Field K] [CharZero K] {m r : ℕ}
    {u v : Fin m → K} (huv : IsPTEUV u v) (e : Fin r ≃ vSupport v) :
    IsDegreeThreePTE (fun j ↦ fromUVX u v (e j).1) (fun j ↦ fromUVY u v (e j).1) := by
  have hpte : IsDegreeThreePTE (fromUVX u v) (fromUVY u v) :=
    (isPTEUV_iff_isDegreeThreePTE_fromUV.mp huv).1
  rw [isDegreeThreePTE_iff] at hpte ⊢
  have hpow : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      ∑ j : Fin r, fromUVX u v (e j).1 ^ k = ∑ j : Fin r, fromUVY u v (e j).1 ^ k := by
    intro k hk1 hk3
    have hsum_all : ∑ i : Fin m, fromUVX u v i ^ k = ∑ i : Fin m, fromUVY u v i ^ k := by
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · simpa using hpte.1
      · exact hpte.2.1
      · exact hpte.2.2
    have hsplit : ∀ f : Fin m → K,
        ∑ i : Fin m, f i ^ k = (∑ i ∈ vSupport v, f i ^ k) +
          ∑ i ∈ (vSupport v)ᶜ, f i ^ k := fun f ↦
      (Finset.sum_add_sum_compl (vSupport v) fun i ↦ f i ^ k).symm
    have hcompl : ∑ i ∈ (vSupport v)ᶜ, fromUVX u v i ^ k =
        ∑ i ∈ (vSupport v)ᶜ, fromUVY u v i ^ k := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hvi : v i = 0 := by
        by_contra hne
        exact (Finset.mem_compl.mp hi) (mem_vSupport_iff.mpr hne)
      simp [fromUVX_apply, fromUVY_apply, hvi]
    rw [hsplit (fromUVX u v), hsplit (fromUVY u v), hcompl] at hsum_all
    have hsub := add_right_cancel hsum_all
    have hconv : ∀ f : Fin m → K,
        ∑ j : Fin r, f (e j).1 ^ k = ∑ i ∈ vSupport v, f i ^ k := fun f ↦ by
      rw [e.sum_comp fun s : vSupport v ↦ f s.1 ^ k]
      exact (Finset.sum_coe_sort (vSupport v) fun i ↦ f i ^ k)
    rw [hconv (fromUVX u v), hconv (fromUVY u v), hsub]
  exact ⟨by simpa using hpow 1 le_rfl (by decide),
    hpow 2 (by decide) (by decide), hpow 3 (by decide) le_rfl⟩

/-- Lifting `u`-coordinates from a smaller degree-3 PTE solution `(x₀, y₀)` on `S` and arbitrary
values `c` outside `S`, shifted so $\sum_i x_i = 0$. -/
noncomputable def liftSupportU {K : Type*} [Field K] {m r : ℕ} (S : Finset (Fin m))
    (e : Fin r ≃ S) (x₀ y₀ : Fin r → K) (c : Fin m → K) (i : Fin m) : K :=
  let xRaw : Fin m → K := fun k ↦ if hk : k ∈ S then x₀ (e.symm ⟨k, hk⟩) else c k
  let yRaw : Fin m → K := fun k ↦ if hk : k ∈ S then y₀ (e.symm ⟨k, hk⟩) else c k
  let b : K := -(∑ k : Fin m, xRaw k) / (m : K)
  toU xRaw yRaw i + b

/-- Lifting `v`-coordinates from a smaller degree-3 PTE solution `(x₀, y₀)` on `S` (zero outside
`S`). -/
noncomputable def liftSupportV {K : Type*} [Field K] {m r : ℕ} (S : Finset (Fin m))
    (e : Fin r ≃ S) (x₀ y₀ : Fin r → K) (i : Fin m) : K :=
  if hi : i ∈ S then (x₀ (e.symm ⟨i, hi⟩) - y₀ (e.symm ⟨i, hi⟩)) / 2 else 0

/-- Unapplied definition of `liftSupportU`. -/
theorem liftSupportU_def {K : Type*} [Field K] {m r : ℕ} (S : Finset (Fin m))
    (e : Fin r ≃ S) (x₀ y₀ : Fin r → K) (c : Fin m → K) :
    liftSupportU S e x₀ y₀ c = fun i ↦
      let xRaw : Fin m → K := fun k ↦ if hk : k ∈ S then x₀ (e.symm ⟨k, hk⟩) else c k
      let yRaw : Fin m → K := fun k ↦ if hk : k ∈ S then y₀ (e.symm ⟨k, hk⟩) else c k
      toU xRaw yRaw i + (-(∑ k : Fin m, xRaw k) / (m : K)) := by
  rfl

/-- Unapplied definition of `liftSupportV`. -/
theorem liftSupportV_def {K : Type*} [Field K] {m r : ℕ} (S : Finset (Fin m))
    (e : Fin r ≃ S) (x₀ y₀ : Fin r → K) :
    liftSupportV S e x₀ y₀ = fun i ↦
      if hi : i ∈ S then (x₀ (e.symm ⟨i, hi⟩) - y₀ (e.symm ⟨i, hi⟩)) / 2 else 0 := by
  rfl

@[simp]
theorem liftSupportV_apply_notMem {K : Type*} [Field K] {m r : ℕ} (S : Finset (Fin m))
    (e : Fin r ≃ S) (x₀ y₀ : Fin r → K) {i : Fin m} (hi : i ∉ S) :
    liftSupportV S e x₀ y₀ i = 0 := by
  simp [liftSupportV, hi]

/-- Lifting any degree-3 PTE solution `(x₀, y₀)` on `S` with arbitrary values `c` outside `S`
produces a zero-sum `IsPTEUV` solution at size `m` supported on `S`. -/
theorem isPTEUV_liftSupport {K : Type*} [Field K] [CharZero K] {m r : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin m)) (e : Fin r ≃ S) {x₀ y₀ : Fin r → K} (hxy : IsDegreeThreePTE x₀ y₀)
    (c : Fin m → K) :
    IsPTEUV (liftSupportU S e x₀ y₀ c) (liftSupportV S e x₀ y₀) := by
  let xRaw : Fin m → K := fun k ↦ if hk : k ∈ S then x₀ (e.symm ⟨k, hk⟩) else c k
  let yRaw : Fin m → K := fun k ↦ if hk : k ∈ S then y₀ (e.symm ⟨k, hk⟩) else c k
  let b : K := -(∑ k : Fin m, xRaw k) / (m : K)
  have hraw : IsDegreeThreePTE xRaw yRaw := by
    rw [isDegreeThreePTE_iff] at hxy ⊢
    have hpow : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        ∑ i : Fin m, xRaw i ^ k = ∑ i : Fin m, yRaw i ^ k := by
      intro k hk1 hk3
      have hsub : ∑ j : Fin r, x₀ j ^ k = ∑ j : Fin r, y₀ j ^ k := by
        rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
        · simpa using hxy.1
        · exact hxy.2.1
        · exact hxy.2.2
      have hx_S : ∑ i ∈ S, xRaw i ^ k = ∑ j : Fin r, x₀ j ^ k := by
        rw [← Finset.sum_coe_sort S fun i ↦ xRaw i ^ k,
          ← e.symm.sum_comp fun j : Fin r ↦ x₀ j ^ k]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [xRaw, s.2]
      have hy_S : ∑ i ∈ S, yRaw i ^ k = ∑ j : Fin r, y₀ j ^ k := by
        rw [← Finset.sum_coe_sort S fun i ↦ yRaw i ^ k,
          ← e.symm.sum_comp fun j : Fin r ↦ y₀ j ^ k]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [yRaw, s.2]
      have hc_eq : ∑ i ∈ Sᶜ, xRaw i ^ k = ∑ i ∈ Sᶜ, yRaw i ^ k :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hni : i ∉ S := Finset.mem_compl.mp hi
          simp [xRaw, yRaw, hni]
      rw [← Finset.sum_add_sum_compl S fun i ↦ xRaw i ^ k,
        ← Finset.sum_add_sum_compl S fun i ↦ yRaw i ^ k, hx_S, hy_S, hsub, hc_eq]
    exact ⟨by simpa using hpow 1 le_rfl (by decide),
      hpow 2 (by decide) (by decide), hpow 3 (by decide) le_rfl⟩
  have hshift : IsDegreeThreePTE (fun i ↦ xRaw i + b) (fun i ↦ yRaw i + b) :=
    hraw.shift b
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ i : Fin m, (xRaw i + b) = 0 := by
    simp only [b, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm0]
    ring
  have huv : IsPTEUV (toU (fun i ↦ xRaw i + b) (fun i ↦ yRaw i + b))
      (toV (fun i ↦ xRaw i + b) (fun i ↦ yRaw i + b)) :=
    isDegreeThreePTE_zeroSum_iff_uv.mp ⟨hshift, hsum⟩
  have hu_eq : liftSupportU S e x₀ y₀ c = toU (fun i ↦ xRaw i + b) (fun i ↦ yRaw i + b) := by
    ext i
    change toU xRaw yRaw i + b = toU (fun i ↦ xRaw i + b) (fun i ↦ yRaw i + b) i
    simp only [toU_apply]
    ring
  have hv_eq : liftSupportV S e x₀ y₀ = toV (fun i ↦ xRaw i + b) (fun i ↦ yRaw i + b) := by
    ext i
    by_cases hi : i ∈ S <;> simp [liftSupportV, toV_apply, xRaw, yRaw, hi]
  rwa [hu_eq, hv_eq]

/-- Existence form of Stratum 2 lifting (`exists_isPTEUV_lift_support`). -/
theorem exists_isPTEUV_lift_support {K : Type*} [Field K] [CharZero K] {m r : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin m)) (e : Fin r ≃ S) {x₀ y₀ : Fin r → K} (hxy : IsDegreeThreePTE x₀ y₀)
    (c : Fin m → K) :
    ∃ u v : Fin m → K, IsPTEUV u v ∧ (∀ i ∉ S, v i = 0) ∧
      (∀ i (hi : i ∈ S), v i = (x₀ (e.symm ⟨i, hi⟩) - y₀ (e.symm ⟨i, hi⟩)) / 2) :=
  ⟨liftSupportU S e x₀ y₀ c, liftSupportV S e x₀ y₀, isPTEUV_liftSupport hm S e hxy c,
    fun _ hi ↦ liftSupportV_apply_notMem S e x₀ y₀ hi, fun i hi ↦ by
      simp [liftSupportV, hi]⟩

/-- Lifting back the restriction to `vSupport v` recovers `(u, v)` identically. -/
theorem liftSupport_restrict_eq {K : Type*} [Field K] [CharZero K] {m r : ℕ} {u v : Fin m → K}
    (huv : IsPTEUV u v) (e : Fin r ≃ vSupport v) :
    liftSupportU (vSupport v) e (fun j ↦ fromUVX u v (e j).1)
        (fun j ↦ fromUVY u v (e j).1) u = u ∧
      liftSupportV (vSupport v) e (fun j ↦ fromUVX u v (e j).1)
        (fun j ↦ fromUVY u v (e j).1) = v := by
  have hsum : ∑ i : Fin m, (if hi : i ∈ vSupport v then
      fromUVX u v (e (e.symm ⟨i, hi⟩)).1 else u i) = 0 := by
    have hfn : (fun i : Fin m ↦ if hi : i ∈ vSupport v then
        fromUVX u v (e (e.symm ⟨i, hi⟩)).1 else u i) = fromUVX u v := by
      ext i
      by_cases hi : i ∈ vSupport v
      · simp [hi]
      · have hvi : v i = 0 := by
          by_contra hne
          exact hi (mem_vSupport_iff.mpr hne)
        simp [hi, fromUVX_apply, hvi]
    rw [hfn]
    exact (isPTEUV_iff_isDegreeThreePTE_fromUV.mp huv).2
  constructor
  · ext i
    simp only [liftSupportU, toU_apply, hsum, neg_zero, zero_div, add_zero]
    by_cases hi : i ∈ vSupport v
    · simp only [hi, ↓reduceDIte, Equiv.apply_symm_apply, fromUVX_apply, fromUVY_apply]
      ring
    · simp [hi]
  · ext i
    by_cases hi : i ∈ vSupport v
    · simp only [liftSupportV, hi, ↓reduceDIte, Equiv.apply_symm_apply,
        fromUVX_apply, fromUVY_apply]
      ring
    · have hvi : v i = 0 := by
        by_contra hne
        exact hi (mem_vSupport_iff.mpr hne)
      simp [liftSupportV, hi, hvi]

/-- Inductive reduction for degenerate fibers ($v \ne 0$ and $\exists i,\, v_i = 0$):
reducing to a zero-sum `IsPTEUV` solution at strictly smaller size $2 \le r < m$ with all
$v_0$-coordinates nonzero. -/
theorem degenerate_fiber_reduction {K : Type*} [Field K] [CharZero K] {m : ℕ} {u v : Fin m → K}
    (huv : IsPTEUV u v) (hv_ne : v ≠ 0) (hv_deg : ∃ i : Fin m, v i = 0) :
    let r := (vSupport v).card
    2 ≤ r ∧ r < m ∧ ∃ (e : Fin r ≃ vSupport v) (u₀ v₀ : Fin r → K) (b : K),
      IsPTEUV u₀ v₀ ∧ (∀ j : Fin r, v₀ j ≠ 0) ∧
        (∀ j : Fin r, fromUVX u v (e j).1 = fromUVX u₀ v₀ j + b ∧
          fromUVY u v (e j).1 = fromUVY u₀ v₀ j + b) ∧
        (∀ i : Fin m, i ∉ vSupport v → v i = 0) := by
  classical
  have hv_sum : ∑ i : Fin m, v i = 0 := (isPTEUV_iff.mp huv).2.1
  have hr2 : 2 ≤ (vSupport v).card := two_le_card_vSupport hv_sum hv_ne
  obtain ⟨i₀, hi₀⟩ := hv_deg
  have hlt : (vSupport v).card < m := by
    have hss : vSupport v ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq ↦ by
      have : i₀ ∈ vSupport v := heq ▸ Finset.mem_univ i₀
      exact (mem_vSupport_iff.mp this) hi₀
    simpa using Finset.card_lt_card hss
  let e : Fin (vSupport v).card ≃ vSupport v := (Finset.equivFin (vSupport v)).symm
  have hpte_r := isDegreeThreePTE_restrict_support huv e
  let x_r : Fin (vSupport v).card → K := fun j ↦ fromUVX u v (e j).1
  let y_r : Fin (vSupport v).card → K := fun j ↦ fromUVY u v (e j).1
  have hr0 : ((vSupport v).card : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let b₀ : K := -(∑ j, x_r j) / ((vSupport v).card : K)
  let u₀ := toU (fun j ↦ x_r j + b₀) (fun j ↦ y_r j + b₀)
  let v₀ := toV (fun j ↦ x_r j + b₀) (fun j ↦ y_r j + b₀)
  have hu₀v₀ : IsPTEUV u₀ v₀ := by
    rw [← isDegreeThreePTE_zeroSum_iff_uv]
    refine ⟨hpte_r.shift b₀, ?_⟩
    simp only [b₀, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hr0]
    ring
  refine ⟨hr2, hlt, e, u₀, v₀, -b₀, hu₀v₀, fun j ↦ ?_, fun j ↦ ?_, fun i hi ↦ ?_⟩
  · have hvj : v (e j).1 ≠ 0 := mem_vSupport_iff.mp (e j).2
    have hveq : v₀ j = v (e j).1 := by
      simp only [v₀, toV_apply, x_r, y_r, fromUVX_apply, fromUVY_apply]
      ring
    rwa [hveq]
  · obtain ⟨hx, hy⟩ := fromUV_toUV (fun k ↦ x_r k + b₀) (fun k ↦ y_r k + b₀)
    have hxj : fromUVX u₀ v₀ j = x_r j + b₀ := congrFun hx j
    have hyj : fromUVY u₀ v₀ j = y_r j + b₀ := congrFun hy j
    exact ⟨by dsimp only [x_r] at hxj; linear_combination -hxj,
      by dsimp only [y_r] at hyj; linear_combination -hyj⟩
  · by_contra hne
    exact hi (mem_vSupport_iff.mpr hne)

/-- Stratum 3 & secant trichotomy (`millicharge.tex`, lines 318–323 & 342–344): given any base
fiber point `s` (`IsPTEUV s v`), every solution `u` on the fiber has `t := u - s ∈ fiberSubspace v`
and either $\sum_i t_i^2 v_i \ne 0$ with `u = secantPoint s t v`, or $\sum_i t_i^2 v_i = 0$ and
$\sum_i s_i t_i v_i = 0$ with the entire line $s + \mu t$ lying in the fiber. -/
theorem isPTEUV_classification_from_section {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {u s v : Fin m → K} (hu : IsPTEUV u v) (hs : IsPTEUV s v) :
    let t : Fin m → K := fun i ↦ u i - s i
    t ∈ fiberSubspace v ∧
      ((∑ i : Fin m, t i ^ 2 * v i ≠ 0 ∧ u = secantPoint s t v) ∨
        (∑ i : Fin m, t i ^ 2 * v i = 0 ∧ ∑ i : Fin m, s i * t i * v i = 0 ∧
          ∀ μ : K, IsPTEUV (fun i ↦ s i + μ * t i) v)) := by
  intro t
  have ht : t ∈ fiberSubspace v := sub_mem_fiberSubspace_of_isPTEUV hu hs
  refine ⟨ht, ?_⟩
  by_cases hq : ∑ i : Fin m, t i ^ 2 * v i = 0
  · have hst : ∑ i : Fin m, s i * t i * v i = 0 := by
      rcases isPTEUV_iff.mp hu with ⟨_, _, _, hu4⟩
      rcases isPTEUV_iff.mp hs with ⟨_, _, _, hs4⟩
      have hu_eq : ∀ i, s i + t i = u i := fun i ↦ by dsimp [t]; ring
      have hdiff : ∑ i : Fin m, (3 * (s i + t i) ^ 2 * v i + v i ^ 3) -
          ∑ i : Fin m, (3 * s i ^ 2 * v i + v i ^ 3) =
          6 * ∑ i : Fin m, s i * t i * v i + 3 * ∑ i : Fin m, t i ^ 2 * v i := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hu_eq] at hdiff
      rw [hu4, hs4, sub_self, hq, mul_zero, add_zero] at hdiff
      exact (mul_eq_zero.mp hdiff.symm).resolve_left (by norm_num : (6 : K) ≠ 0)
    refine Or.inr ⟨hq, hst, fun μ ↦ ?_⟩
    rcases isPTEUV_iff.mp hs with ⟨hs1, hs2, hs3, hs4⟩
    rcases mem_fiberSubspace_iff.mp ht with ⟨ht1, ht2⟩
    rw [isPTEUV_iff]
    refine ⟨?_, hs2, ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs1, ht1, mul_zero, add_zero]
    · simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
        hs3, ht2, mul_zero, add_zero]
    · calc
        ∑ i : Fin m, (3 * (s i + μ * t i) ^ 2 * v i + v i ^ 3) =
            (∑ i : Fin m, (3 * s i ^ 2 * v i + v i ^ 3)) +
              6 * μ * (∑ i : Fin m, s i * t i * v i) +
              3 * μ ^ 2 * (∑ i : Fin m, t i ^ 2 * v i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hs4, hst, hq]; ring
  · exact Or.inl ⟨hq, (secantPoint_sub_eq hu hs hq).symm⟩

/-- Specialization of `isPTEUV_classification_from_section` to the global section `sectionU v`. -/
theorem isPTEUV_classification_from_sectionU {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {u v : Fin m → K} (huv : IsPTEUV u v) :
    let t : Fin m → K := fun i ↦ u i - sectionU v i
    t ∈ fiberSubspace v ∧
      ((∑ i : Fin m, t i ^ 2 * v i ≠ 0 ∧ u = secantPoint (sectionU v) t v) ∨
        (∑ i : Fin m, t i ^ 2 * v i = 0 ∧ ∑ i : Fin m, sectionU v i * t i * v i = 0 ∧
          ∀ μ : K, IsPTEUV (fun i ↦ sectionU v i + μ * t i) v)) :=
  isPTEUV_classification_from_section huv (isPTEUV_sectionU (isPTEUV_iff.mp huv).2.1)

/-- Stratum 4 (cone vertex $u = 0$): `IsPTEUV 0 v` holds iff $\sum_i v_i = 0 \wedge \sum_i v_i^3 =
0$. -/
theorem isPTEUV_zero_u_iff {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) :
    IsPTEUV 0 v ↔ (∑ i : Fin m, v i = 0) ∧ (∑ i : Fin m, v i ^ 3 = 0) := by
  simp [isPTEUV_iff]

/-- Stratum 4 (cone ruling): when $\sum_i v_i^3 = 0$, every solution $(u, v)$ generates an entire
line $(\alpha u, v)$ of solutions in the fiber. -/
theorem isPTEUV_smul_of_sum_cube_zero {R : Type*} [CommRing R] {m : ℕ} {u v : Fin m → R}
    (huv : IsPTEUV u v) (hcube : ∑ i : Fin m, v i ^ 3 = 0) (α : R) :
    IsPTEUV (fun i ↦ α * u i) v := by
  rcases isPTEUV_iff.mp huv with ⟨hu1, hv1, huv1, hc⟩
  rw [isPTEUV_iff]
  have hq : ∑ i : Fin m, 3 * u i ^ 2 * v i = 0 := by
    have hsplit : ∑ i : Fin m, (3 * u i ^ 2 * v i + v i ^ 3) =
        (∑ i : Fin m, 3 * u i ^ 2 * v i) + ∑ i : Fin m, v i ^ 3 :=
      Finset.sum_add_distrib
    rw [hc, hcube, add_zero] at hsplit
    exact hsplit.symm
  refine ⟨by rw [← Finset.mul_sum, hu1, mul_zero], hv1, ?_, ?_⟩
  · calc
      ∑ i : Fin m, α * u i * v i = α * ∑ i : Fin m, u i * v i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [huv1, mul_zero]
  · calc
      ∑ i : Fin m, (3 * (α * u i) ^ 2 * v i + v i ^ 3) =
          α ^ 2 * (∑ i : Fin m, 3 * u i ^ 2 * v i) + ∑ i : Fin m, v i ^ 3 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hq, hcube, mul_zero, add_zero]

/-- On every smooth fiber ($\sum_i v_i^3 \ne 0$), `sectionU v ≠ 0`. -/
theorem sectionU_ne_zero_of_sum_cube_ne_zero {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {v : Fin m → K} (hv_sum : ∑ i : Fin m, v i = 0) (hcube : ∑ i : Fin m, v i ^ 3 ≠ 0) :
    sectionU v ≠ 0 := by
  intro h0
  have hs := isPTEUV_sectionU hv_sum
  rw [h0, isPTEUV_zero_u_iff] at hs
  exact hcube hs.2

/-- Exhaustive 4-stratum partition of $X_m(K)$ (`affineOrbitPointSet K m`). -/
theorem mem_affineOrbitPointSet_strata {K : Type*} [Field K] {m : ℕ}
    {P : Projectivization K (Fin (2 * m) → K)} (hP : P ∈ affineOrbitPointSet K m) :
    let u : Fin m → K := fun i ↦ P.rep (uCoord i)
    let v : Fin m → K := fun i ↦ P.rep (vCoord i)
    IsPTEUV u v ∧
      (v = 0 ∨ (v ≠ 0 ∧ ∃ i : Fin m, v i = 0) ∨
        ((∀ i : Fin m, v i ≠ 0) ∧ ∑ i : Fin m, v i ^ 3 ≠ 0) ∨
        ((∀ i : Fin m, v i ≠ 0) ∧ ∑ i : Fin m, v i ^ 3 = 0)) := by
  intro u v
  have huv : IsPTEUV u v := by
    rw [← mem_affineOrbitPointSet_mk_iff u v]
    · simpa [u, v, joinUV_split, Projectivization.mk_rep] using hP
    · rw [joinUV_split]
      exact P.rep_ne_zero
  refine ⟨huv, ?_⟩
  by_cases hv0 : v = 0
  · exact Or.inl hv0
  · by_cases hdeg : ∃ i : Fin m, v i = 0
    · exact Or.inr (Or.inl ⟨hv0, hdeg⟩)
    · push Not at hdeg
      by_cases hcube : ∑ i : Fin m, v i ^ 3 = 0
      · exact Or.inr (Or.inr (Or.inr ⟨hdeg, hcube⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hdeg, hcube⟩))

end FourStrata

/-! ### 2. Cone base cubic $V(\sum v_i, \sum v_i^3)$: $m = 4$ Clebsch and $m \ge 5$ Allanach -/

section ConeBaseCubic

/-- Defining homogeneous forms $\sum_i v_i$ and $\sum_i v_i^3$ of the cone-base hypersurface
$V(\sum v_i, \sum v_i^3) \subset \mathbb{P}^{m-1}_K$. -/
noncomputable def coneBasePoly (K : Type*) [CommRing K] (m : ℕ) :
    Fin 2 → MvPolynomial (Fin m) K
  | 0 => ∑ i : Fin m, MvPolynomial.X i
  | 1 => ∑ i : Fin m, MvPolynomial.X i ^ 3

/-- Unapplied definition of `coneBasePoly`. -/
theorem coneBasePoly_def (K : Type*) [CommRing K] (m : ℕ) :
    coneBasePoly K m = fun j ↦ match j with
      | 0 => ∑ i : Fin m, MvPolynomial.X i
      | 1 => ∑ i : Fin m, MvPolynomial.X i ^ 3 := by
  ext j
  fin_cases j <;> rfl

@[simp]
theorem coneBasePoly_zero (K : Type*) [CommRing K] (m : ℕ) :
    coneBasePoly K m 0 = ∑ i : Fin m, MvPolynomial.X i := by
  rfl

@[simp]
theorem coneBasePoly_one (K : Type*) [CommRing K] (m : ℕ) :
    coneBasePoly K m 1 = ∑ i : Fin m, MvPolynomial.X i ^ 3 := by
  rfl

theorem isHomogeneous_coneBasePoly (K : Type*) [CommRing K] (m : ℕ) (j : Fin 2) :
    (coneBasePoly K m j).IsHomogeneous (if j = 0 then 1 else 3) := by
  fin_cases j
  · simp [IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X K i]
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, coneBasePoly_one]
    exact IsHomogeneous.sum _ _ _ fun i _ ↦ by simpa using (isHomogeneous_X K i).pow 3

/-- Projective cone-base variety $V(\sum_i v_i, \sum_i v_i^3) \subseteq \mathbb{P}_K(K^m)$. -/
noncomputable def coneBasePointSet (K : Type*) [Field K] (m : ℕ) :
    Set (Projectivization K (Fin m → K)) :=
  Projectivization.zeroLocus (coneBasePoly K m)

/-- Unapplied definition of `coneBasePointSet`. -/
theorem coneBasePointSet_def (K : Type*) [Field K] (m : ℕ) :
    coneBasePointSet K m = Projectivization.zeroLocus (coneBasePoly K m) := by
  rfl

@[simp, grind =]
theorem mem_coneBasePointSet_mk_iff {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ coneBasePointSet K m ↔
      (∑ i : Fin m, v i = 0) ∧ (∑ i : Fin m, v i ^ 3 = 0) := by
  rw [coneBasePointSet_def,
    Projectivization.mk_mem_zeroLocus_iff (fun j ↦ isHomogeneous_coneBasePoly K m j),
    Fin.forall_fin_two]
  simp

/-- Clebsch diagonal cubic factorization at $m = 4$: on $\sum_{i=0}^3 v_i = 0$,
$\sum_{i=0}^3 v_i^3 = -3 (v_0 + v_1)(v_0 + v_2)(v_1 + v 2)$. -/
theorem sum_cube_four_eq_of_sum_zero {R : Type*} [CommRing R] {v : Fin 4 → R}
    (hv : ∑ i : Fin 4, v i = 0) :
    ∑ i : Fin 4, v i ^ 3 = -3 * (v 0 + v 1) * (v 0 + v 2) * (v 1 + v 2) := by
  rw [Fin.sum_univ_four] at hv ⊢
  have hv3 : v 3 = -(v 0 + v 1 + v 2) := by linear_combination hv
  rw [hv3]
  ring

theorem sum_cube_four_eq_zero_iff {K : Type*} [Field K] [CharZero K] {v : Fin 4 → K}
    (hv : ∑ i : Fin 4, v i = 0) :
    ∑ i : Fin 4, v i ^ 3 = 0 ↔ v 0 + v 1 = 0 ∨ v 0 + v 2 = 0 ∨ v 1 + v 2 = 0 := by
  rw [sum_cube_four_eq_of_sum_zero hv]
  simp [mul_eq_zero, or_assoc]

/-- First Clebsch $\mathbb{P}^1$ component $\{[a : -a : b : -b]\} \subset \mathbb{P}^3$. -/
def clebschLine1 (K : Type*) [Field K] : Submodule K (Fin 4 → K) where
  carrier := {v | v 1 = -v 0 ∧ v 3 = -v 2}
  zero_mem' := by simp
  add_mem' {_ _} h1 h2 := ⟨by simp [h1.1, h2.1]; ring, by simp [h1.2, h2.2]; ring⟩
  smul_mem' _ {_} h := ⟨by simp [h.1], by simp [h.2]⟩

/-- Second Clebsch $\mathbb{P}^1$ component $\{[a : b : -a : -b]\} \subset \mathbb{P}^3$. -/
def clebschLine2 (K : Type*) [Field K] : Submodule K (Fin 4 → K) where
  carrier := {v | v 2 = -v 0 ∧ v 3 = -v 1}
  zero_mem' := by simp
  add_mem' {_ _} h1 h2 := ⟨by simp [h1.1, h2.1]; ring, by simp [h1.2, h2.2]; ring⟩
  smul_mem' _ {_} h := ⟨by simp [h.1], by simp [h.2]⟩

/-- Third Clebsch $\mathbb{P}^1$ component $\{[a : b : -b : -a]\} \subset \mathbb{P}^3$. -/
def clebschLine3 (K : Type*) [Field K] : Submodule K (Fin 4 → K) where
  carrier := {v | v 2 = -v 1 ∧ v 3 = -v 0}
  zero_mem' := by simp
  add_mem' {_ _} h1 h2 := ⟨by simp [h1.1, h2.1]; ring, by simp [h1.2, h2.2]; ring⟩
  smul_mem' _ {_} h := ⟨by simp [h.1], by simp [h.2]⟩

@[simp] theorem mem_clebschLine1_iff {K : Type*} [Field K] {v : Fin 4 → K} :
    v ∈ clebschLine1 K ↔ v 1 = -v 0 ∧ v 3 = -v 2 := by rfl
@[simp] theorem mem_clebschLine2_iff {K : Type*} [Field K] {v : Fin 4 → K} :
    v ∈ clebschLine2 K ↔ v 2 = -v 0 ∧ v 3 = -v 1 := by rfl
@[simp] theorem mem_clebschLine3_iff {K : Type*} [Field K] {v : Fin 4 → K} :
    v ∈ clebschLine3 K ↔ v 2 = -v 1 ∧ v 3 = -v 0 := by rfl

/-- At $m = 4$, `coneBasePointSet K 4` is the union of the three projective lines
$\{[a : -a : b : -b]\}$, $\{[a : b : -a : -b]\}$, and $\{[a : b : -b : -a]\}$. -/
theorem coneBasePointSet_four_eq_union {K : Type*} [Field K] [CharZero K] :
    coneBasePointSet K 4 =
      ((clebschLine1 K).projectivization : Set (ℙ K (Fin 4 → K))) ∪
        ((clebschLine2 K).projectivization : Set (ℙ K (Fin 4 → K))) ∪
        ((clebschLine3 K).projectivization : Set (ℙ K (Fin 4 → K))) := by
  ext P
  rw [← P.mk_rep, mem_coneBasePointSet_mk_iff P.rep P.rep_ne_zero]
  simp only [Set.mem_union, SetLike.mem_coe,
    Submodule.mk_mem_projectivization_iff _ P.rep_ne_zero,
    mem_clebschLine1_iff, mem_clebschLine2_iff, mem_clebschLine3_iff]
  constructor
  · rintro ⟨hv1, hv3⟩
    have hfac := (sum_cube_four_eq_zero_iff hv1).mp hv3
    rw [Fin.sum_univ_four] at hv1
    rcases hfac with h01 | h02 | h12
    · exact Or.inl (Or.inl ⟨by linear_combination h01, by linear_combination hv1 - h01⟩)
    · exact Or.inl (Or.inr ⟨by linear_combination h02, by linear_combination hv1 - h02⟩)
    · exact Or.inr ⟨by linear_combination h12, by linear_combination hv1 - h12⟩
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · have hv1 : ∑ i : Fin 4, P.rep i = 0 := by rw [Fin.sum_univ_four, h1, h2]; ring
      exact ⟨hv1, (sum_cube_four_eq_zero_iff hv1).mpr (Or.inl (by rw [h1]; ring))⟩
    · have hv1 : ∑ i : Fin 4, P.rep i = 0 := by rw [Fin.sum_univ_four, h1, h2]; ring
      exact ⟨hv1, (sum_cube_four_eq_zero_iff hv1).mpr (Or.inr (Or.inl (by rw [h1]; ring)))⟩
    · have hv1 : ∑ i : Fin 4, P.rep i = 0 := by rw [Fin.sum_univ_four, h1, h2]; ring
      exact ⟨hv1, (sum_cube_four_eq_zero_iff hv1).mpr (Or.inr (Or.inr (by rw [h1]; ring)))⟩

/-- For $m = 4$, `coneBasePointSet K 4` is reducible in `projZariskiTopology K (Fin 4)`
(non-irreducible union of three projective lines). -/
theorem not_isIrreducible_coneBasePointSet_four {K : Type*} [Field K] [CharZero K] :
    ¬ @IsIrreducible (ℙ K (Fin 4 → K)) (Projectivization.projZariskiTopology K (Fin 4))
      (coneBasePointSet K 4) := by
  let _ : TopologicalSpace (ℙ K (Fin 4 → K)) := Projectivization.projZariskiTopology K (Fin 4)
  intro hirr
  let Z1 : Set (ℙ K (Fin 4 → K)) := (clebschLine1 K).projectivization
  let Z23 : Set (ℙ K (Fin 4 → K)) :=
    ((clebschLine2 K).projectivization : Set (ℙ K (Fin 4 → K))) ∪
      ((clebschLine3 K).projectivization : Set (ℙ K (Fin 4 → K)))
  have hclosed_sub : ∀ L : Submodule K (Fin 4 → K),
      IsClosed (L.projectivization : Set (ℙ K (Fin 4 → K))) := by
    intro L
    rw [Projectivization.isClosed_projZariski_iff_isClosed_affineCone]
    have hcone : Projectivization.affineCone (L.projectivization : Set (ℙ K (Fin 4 → K))) =
        (L : Set (Fin 4 → K)) := by
      ext v
      by_cases hv : v = 0
      · subst hv; simp
      · simp [Projectivization.mem_affineCone_iff_mk_mem hv,
          Submodule.mk_mem_projectivization_iff _ hv]
    rw [hcone]
    exact AlgebraicGeometry.isClosed_affineZariski_submodule L
  have hsub : coneBasePointSet K 4 ⊆ Z1 ∪ Z23 := by
    rw [coneBasePointSet_four_eq_union, Set.union_assoc]
  rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hirr.isPreirreducible) Z1 Z23
      (hclosed_sub (clebschLine1 K))
      ((hclosed_sub (clebschLine2 K)).union (hclosed_sub (clebschLine3 K))) hsub with h1 | h23
  · let p : Fin 4 → K := ![1, 0, -1, 0]
    have hp0 : p ≠ 0 := fun h ↦ by have h0 := congrFun h (0 : Fin 4); simp [p] at h0
    have hmem : Projectivization.mk K p hp0 ∈ coneBasePointSet K 4 := by
      rw [coneBasePointSet_four_eq_union]
      refine Or.inl (Or.inr ?_)
      rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff _ hp0, mem_clebschLine2_iff]
      simp [p]
    have hbad := h1 hmem
    rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff _ hp0, mem_clebschLine1_iff] at hbad
    have h01 : (0 : K) = -1 := by simpa [p] using hbad.1
    exact zero_ne_one (by linear_combination -h01)
  · let p : Fin 4 → K := ![1, -1, 0, 0]
    have hp0 : p ≠ 0 := fun h ↦ by have h0 := congrFun h (0 : Fin 4); simp [p] at h0
    have hmem : Projectivization.mk K p hp0 ∈ coneBasePointSet K 4 := by
      rw [coneBasePointSet_four_eq_union]
      refine Or.inl (Or.inl ?_)
      rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff _ hp0, mem_clebschLine1_iff]
      simp [p]
    rcases h23 hmem with h2 | h3
    · rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff _ hp0, mem_clebschLine2_iff] at h2
      have h01 : (0 : K) = -1 := by simpa [p] using h2.1
      exact zero_ne_one (by linear_combination -h01)
    · rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff _ hp0, mem_clebschLine3_iff] at h3
      have h01 : (0 : K) = -(-1 : K) := by simpa [p] using h3.1
      exact zero_ne_one (by linear_combination h01)

section AllanachParameterization

/-- First Allanach linear subspace $M_1 \subset V(\sum v_i, \sum v_i^3)$ pairing
$(v_{2j}, v_{2j+1})$ with $v_{2j} + v_{2j+1} = 0$ (and $v_{m-1} = 0$ if $m$ is odd). -/
def allanachM1 (K : Type*) [Field K] (m : ℕ) : Submodule K (Fin m → K) where
  carrier := {w |
    (∀ i : Fin m, i.1 % 2 = 0 → ∀ h : i.1 + 1 < m, w ⟨i.1 + 1, h⟩ = -w i) ∧
    (∀ i : Fin m, i.1 % 2 = 0 → i.1 + 1 = m → w i = 0)}
  zero_mem' := ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩
  add_mem' {_ _} h1 h2 :=
    ⟨fun i hi h ↦ by simp [h1.1 i hi h, h2.1 i hi h]; ring,
     fun i hi h ↦ by simp [h1.2 i hi h, h2.2 i hi h]⟩
  smul_mem' _ {_} h :=
    ⟨fun i hi hlt ↦ by simp [h.1 i hi hlt],
     fun i hi heq ↦ by simp [h.2 i hi heq]⟩

/-- Second Allanach linear subspace $M_2 \subset V(\sum v_i, \sum v_i^3)$ pairing
$(v_{2j+1}, v_{2j+2})$ with $v_0 = 0$ and $v_{2j+1} + v_{2j+2} = 0$ (and $v_{m-1} = 0$ if $m$ is
even). -/
def allanachM2 (K : Type*) [Field K] (m : ℕ) : Submodule K (Fin m → K) where
  carrier := {w |
    (∀ h : 0 < m, w ⟨0, h⟩ = 0) ∧
    (∀ i : Fin m, i.1 % 2 = 1 → ∀ h : i.1 + 1 < m, w ⟨i.1 + 1, h⟩ = -w i) ∧
    (∀ i : Fin m, i.1 % 2 = 1 → i.1 + 1 = m → w i = 0)}
  zero_mem' := ⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩
  add_mem' {_ _} h1 h2 :=
    ⟨fun h ↦ by simp [h1.1 h, h2.1 h],
     fun i hi hlt ↦ by simp [h1.2.1 i hi hlt, h2.2.1 i hi hlt]; ring,
     fun i hi heq ↦ by simp [h1.2.2 i hi heq, h2.2.2 i hi heq]⟩
  smul_mem' _ {_} h :=
    ⟨fun h0 ↦ by simp [h.1 h0],
     fun i hi hlt ↦ by simp [h.2.1 i hi hlt],
     fun i hi heq ↦ by simp [h.2.2 i hi heq]⟩

@[simp]
theorem mem_allanachM1_iff {K : Type*} [Field K] {m : ℕ} {w : Fin m → K} :
    w ∈ allanachM1 K m ↔
      (∀ i : Fin m, i.1 % 2 = 0 → ∀ h : i.1 + 1 < m, w ⟨i.1 + 1, h⟩ = -w i) ∧
      (∀ i : Fin m, i.1 % 2 = 0 → i.1 + 1 = m → w i = 0) := by
  rfl

@[simp]
theorem mem_allanachM2_iff {K : Type*} [Field K] {m : ℕ} {w : Fin m → K} :
    w ∈ allanachM2 K m ↔
      (∀ h : 0 < m, w ⟨0, h⟩ = 0) ∧
      (∀ i : Fin m, i.1 % 2 = 1 → ∀ h : i.1 + 1 < m, w ⟨i.1 + 1, h⟩ = -w i) ∧
      (∀ i : Fin m, i.1 % 2 = 1 → i.1 + 1 = m → w i = 0) := by
  rfl

private theorem sum_oddFunc_mem_allanachM1 {K : Type*} [Field K] {m : ℕ} {w : Fin m → K}
    (hw : w ∈ allanachM1 K m) (f : K → K) (hf0 : f 0 = 0) (hfneg : ∀ x, f (-x) = -f x) :
    ∑ i : Fin m, f (w i) = 0 := by
  rw [mem_allanachM1_iff] at hw
  have hprefix : ∀ j : ℕ, 2 * j ≤ m →
      ∑ i : Fin m, (if i.1 < 2 * j then f (w i) else 0) = 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj2 : 2 * j ≤ m := by omega
      have hdiff : ∑ i : Fin m, (if i.1 < 2 * (j + 1) then f (w i) else 0) =
          (∑ i : Fin m, (if i.1 < 2 * j then f (w i) else 0)) +
            (f (w ⟨2 * j, by omega⟩) + f (w ⟨2 * j + 1, by omega⟩)) := by
        have hstep : ∀ i : Fin m,
            (if i.1 < 2 * (j + 1) then f (w i) else 0) =
              (if i.1 < 2 * j then f (w i) else 0) +
                (if i = ⟨2 * j, by omega⟩ then f (w i) else 0) +
                (if i = ⟨2 * j + 1, by omega⟩ then f (w i) else 0) := by
          intro i
          simp only [Fin.ext_iff]
          split_ifs <;> first | omega | ring
        rw [Finset.sum_congr rfl fun i _ ↦ hstep i]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hdiff, ih hj2, zero_add,
        hw.1 ⟨2 * j, by omega⟩ (by dsimp; omega) (by dsimp; omega), hfneg, add_neg_cancel]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans (hprefix k (by omega))
    have := i.2
    simp [show i.1 < 2 * k by omega]
  · have hstep : ∀ i : Fin (2 * k + 1),
        f (w i) = (if i.1 < 2 * k then f (w i) else 0) +
          (if i = ⟨2 * k, by omega⟩ then f (w i) else 0) := by
      intro i
      simp only [Fin.ext_iff]
      split_ifs <;> first | (exfalso; have := i.2; omega) | ring
    rw [Finset.sum_congr rfl fun i _ ↦ hstep i]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hprefix k (by omega), zero_add,
      hw.2 ⟨2 * k, by omega⟩ (by dsimp; omega) rfl, hf0]

private theorem sum_oddFunc_mem_allanachM2 {K : Type*} [Field K] {m : ℕ} {w : Fin m → K}
    (hw : w ∈ allanachM2 K m) (f : K → K) (hf0 : f 0 = 0) (hfneg : ∀ x, f (-x) = -f x) :
    ∑ i : Fin m, f (w i) = 0 := by
  rw [mem_allanachM2_iff] at hw
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · have hprefix : ∀ j : ℕ, 2 * j + 1 ≤ m →
        ∑ i : Fin m, (if i.1 < 2 * j + 1 then f (w i) else 0) = 0 := by
      intro j hj
      induction j with
      | zero =>
        have hstep : ∀ i : Fin m,
            (if i.1 < 1 then f (w i) else 0) = if i = ⟨0, hm_pos⟩ then f (w i) else 0 := by
          intro i
          simp only [Fin.ext_iff]
          split_ifs <;> first | omega | rfl
        rw [Finset.sum_congr rfl fun i _ ↦ hstep i]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hw.1 hm_pos, hf0]
      | succ j ih =>
        have hj1 : 2 * j + 1 ≤ m := by omega
        have hdiff : ∑ i : Fin m, (if i.1 < 2 * (j + 1) + 1 then f (w i) else 0) =
            (∑ i : Fin m, (if i.1 < 2 * j + 1 then f (w i) else 0)) +
              (f (w ⟨2 * j + 1, by omega⟩) + f (w ⟨2 * j + 2, by omega⟩)) := by
          have hstep : ∀ i : Fin m,
              (if i.1 < 2 * (j + 1) + 1 then f (w i) else 0) =
                (if i.1 < 2 * j + 1 then f (w i) else 0) +
                  (if i = ⟨2 * j + 1, by omega⟩ then f (w i) else 0) +
                  (if i = ⟨2 * j + 2, by omega⟩ then f (w i) else 0) := by
            intro i
            simp only [Fin.ext_iff]
            split_ifs <;> first | omega | ring
          rw [Finset.sum_congr rfl fun i _ ↦ hstep i]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        rw [hdiff, ih hj1, zero_add,
          hw.2.1 ⟨2 * j + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
          hfneg, add_neg_cancel]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hstep : ∀ i : Fin (j + 1 + (j + 1)),
          f (w i) = (if i.1 < 2 * j + 1 then f (w i) else 0) +
            (if i = ⟨2 * j + 1, by omega⟩ then f (w i) else 0) := by
        intro i
        simp only [Fin.ext_iff]
        split_ifs <;> first | (exfalso; have := i.2; omega) | ring
      rw [Finset.sum_congr rfl fun i _ ↦ hstep i]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hprefix j (by omega), zero_add,
        hw.2.2 ⟨2 * j + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega), hf0]
    · refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans (hprefix k (by omega))
      have := i.2
      simp [show i.1 < 2 * k + 1 by omega]

theorem sum_eq_zero_of_mem_allanachM1 {K : Type*} [Field K] {m : ℕ} {w : Fin m → K}
    (hw : w ∈ allanachM1 K m) : ∑ i : Fin m, w i = 0 :=
  sum_oddFunc_mem_allanachM1 hw id rfl (fun _ ↦ rfl)

theorem sum_cube_eq_zero_of_mem_allanachM1 {K : Type*} [Field K] {m : ℕ} {w : Fin m → K}
    (hw : w ∈ allanachM1 K m) : ∑ i : Fin m, w i ^ 3 = 0 :=
  sum_oddFunc_mem_allanachM1 hw (· ^ 3) (by simp) (fun x ↦ by ring)

theorem sum_eq_zero_of_mem_allanachM2 {K : Type*} [Field K] {m : ℕ} {w : Fin m → K}
    (hw : w ∈ allanachM2 K m) : ∑ i : Fin m, w i = 0 :=
  sum_oddFunc_mem_allanachM2 hw id rfl (fun _ ↦ rfl)

theorem sum_cube_eq_zero_of_mem_allanachM2 {K : Type*} [Field K] {m : ℕ} {w : Fin m → K}
    (hw : w ∈ allanachM2 K m) : ∑ i : Fin m, w i ^ 3 = 0 :=
  sum_oddFunc_mem_allanachM2 hw (· ^ 3) (by simp) (fun x ↦ by ring)

/-- `allanachM1` and `allanachM2` intersect trivially ($M_1 \cap M_2 = \{0\}$). -/
theorem disjoint_allanachM1_allanachM2 {K : Type*} [Field K] {m : ℕ} :
    Disjoint (allanachM1 K m) (allanachM2 K m) := by
  rw [Submodule.disjoint_def]
  intro w hw1 hw2
  rw [mem_allanachM1_iff] at hw1
  rw [mem_allanachM2_iff] at hw2
  have hzero : ∀ n : ℕ, ∀ hn : n < m, w ⟨n, hn⟩ = 0 := by
    intro n
    induction n with
    | zero => intro hn; exact hw2.1 hn
    | succ k ih =>
      intro hk
      by_cases hev : k % 2 = 0
      · rw [hw1.1 ⟨k, by omega⟩ (by dsimp; exact hev) hk, ih (by omega), neg_zero]
      · have hodd : k % 2 = 1 := by omega
        rw [hw2.2.1 ⟨k, by omega⟩ (by dsimp; exact hodd) hk, ih (by omega), neg_zero]
  ext i
  exact hzero i.1 i.2

/-- Partial sum $\sum_{j \le k} v_j$ of an $m$-tuple `v`. -/
def partialSum {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) (k : ℕ) : R :=
  ∑ i : Fin m, if i.1 ≤ k then v i else 0

private theorem partialSum_zero {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) (v : Fin m → R) :
    partialSum v 0 = v ⟨0, hm⟩ := by
  have hfn : ∀ i : Fin m, (if i.1 ≤ 0 then v i else 0) = if i = ⟨0, hm⟩ then v i else 0 := by
    intro i; simp only [Fin.ext_iff]; split_ifs <;> first | omega | rfl
  rw [partialSum, Finset.sum_congr rfl fun i _ ↦ hfn i]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem partialSum_succ_sub {R : Type*} [CommRing R] {m k : ℕ} (hk : k + 1 < m)
    (v : Fin m → R) :
    partialSum v (k + 1) - partialSum v k = v ⟨k + 1, hk⟩ := by
  have hfn : ∀ i : Fin m, (if i.1 ≤ k + 1 then v i else 0) =
      (if i.1 ≤ k then v i else 0) + if i = ⟨k + 1, hk⟩ then v i else 0 := by
    intro i; simp only [Fin.ext_iff]; split_ifs <;> first | omega | ring
  rw [partialSum, partialSum, Finset.sum_congr rfl fun i _ ↦ hfn i]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private theorem partialSum_last {R : Type*} [CommRing R] {m : ℕ} (_hm : 1 ≤ m) (v : Fin m → R) :
    partialSum v (m - 1) = ∑ i : Fin m, v i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 ≤ m - 1 := by have := i.2; omega
  simp [hi]

/-- Explicit $M_1$ projection of `v` via even-index partial sums. -/
def allanachSplit1 {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) (i : Fin m) : R :=
  if i.1 % 2 = 0 then (if i.1 + 1 < m then partialSum v i.1 else 0)
  else -partialSum v (i.1 - 1)

/-- Explicit $M_2$ projection of `v` via odd-index partial sums. -/
def allanachSplit2 {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) (i : Fin m) : R :=
  if i.1 = 0 then 0
  else if i.1 % 2 = 1 then (if i.1 + 1 < m then partialSum v i.1 else 0)
  else -partialSum v (i.1 - 1)

theorem allanachSplit1_mem {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) :
    allanachSplit1 v ∈ allanachM1 K m := by
  rw [mem_allanachM1_iff]
  refine ⟨fun i hi hlt ↦ ?_, fun i hi heq ↦ ?_⟩
  · have hodd : (i.1 + 1) % 2 = 1 := by omega
    simp [allanachSplit1, hi, hlt, hodd]
  · have hnot : ¬ (i.1 + 1 < m) := by omega
    simp [allanachSplit1, hi, hnot]

theorem allanachSplit2_mem {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) :
    allanachSplit2 v ∈ allanachM2 K m := by
  rw [mem_allanachM2_iff]
  refine ⟨fun _ ↦ by simp [allanachSplit2], fun i hi hlt ↦ ?_, fun i hi heq ↦ ?_⟩
  · have hev : (i.1 + 1) % 2 = 0 := by omega
    simp [allanachSplit2, show i.1 ≠ 0 by omega, hi, hlt, hev]
  · have hnot : ¬ (i.1 + 1 < m) := by omega
    simp [allanachSplit2, show i.1 ≠ 0 by omega, hi, hnot]

theorem allanachSplit_add_eq {R : Type*} [CommRing R] {m : ℕ} {v : Fin m → R}
    (hv : ∑ i : Fin m, v i = 0) :
    allanachSplit1 v + allanachSplit2 v = v := by
  ext i
  simp only [Pi.add_apply, allanachSplit1, allanachSplit2]
  have hm : 1 ≤ m := by have := i.2; omega
  by_cases hi0 : i.1 = 0
  · obtain rfl : i = ⟨0, hm⟩ := Fin.ext hi0
    by_cases h1m : 1 < m
    · simp only [Nat.zero_mod, h1m, ↓reduceIte, add_zero]
      exact partialSum_zero hm v
    · obtain rfl : m = 1 := by omega
      simp only [Nat.zero_mod, lt_self_iff_false, ↓reduceIte, add_zero]
      exact (by simpa using hv : v 0 = 0).symm
  · have hprev : (i.1 - 1) + 1 = i.1 := by omega
    have hsub : partialSum v i.1 - partialSum v (i.1 - 1) = v i := by
      have h := partialSum_succ_sub (R := R) (k := i.1 - 1) (by omega : (i.1 - 1) + 1 < m) v
      have hidx : (⟨(i.1 - 1) + 1, by omega⟩ : Fin m) = i := Fin.ext hprev
      rw [hidx, hprev] at h
      exact h
    by_cases hev : i.1 % 2 = 0
    · by_cases hlt : i.1 + 1 < m
      · simp only [hi0, hev, zero_ne_one, hlt, ↓reduceIte]
        linear_combination hsub
      · have hlast : i.1 = m - 1 := by have := i.2; omega
        have hps : partialSum v i.1 = 0 := by rw [hlast, partialSum_last hm v, hv]
        simp only [hi0, hev, zero_ne_one, hlt, ↓reduceIte]
        linear_combination hsub - hps
    · have hodd : i.1 % 2 = 1 := by omega
      by_cases hlt : i.1 + 1 < m
      · simp only [hi0, hodd, one_ne_zero, hlt, ↓reduceIte]
        linear_combination hsub
      · have hlast : i.1 = m - 1 := by have := i.2; omega
        have hps : partialSum v i.1 = 0 := by rw [hlast, partialSum_last hm v, hv]
        simp only [hi0, hodd, one_ne_zero, hlt, ↓reduceIte]
        linear_combination hsub - hps

/-- Uniqueness of the direct-sum decomposition $H = M_1 \oplus M_2$. -/
theorem allanachSplit_unique {K : Type*} [Field K] {m : ℕ} {v m₁ m₂ : Fin m → K}
    (hm1 : m₁ ∈ allanachM1 K m) (hm2 : m₂ ∈ allanachM2 K m)
    (hv : m₁ + m₂ = v) :
    m₁ = allanachSplit1 v ∧ m₂ = allanachSplit2 v := by
  have hvsum : ∑ i : Fin m, v i = 0 := by
    rw [← hv]
    simp [Pi.add_apply, Finset.sum_add_distrib, sum_eq_zero_of_mem_allanachM1 hm1,
      sum_eq_zero_of_mem_allanachM2 hm2]
  have hdiff : m₁ - allanachSplit1 v = allanachSplit2 v - m₂ := by
    have hadd := allanachSplit_add_eq hvsum
    ext i
    simp only [Pi.sub_apply]
    have h := congrFun (hv.trans hadd.symm) i
    simp only [Pi.add_apply] at h
    linear_combination h
  have hmem1 : m₁ - allanachSplit1 v ∈ allanachM1 K m :=
    (allanachM1 K m).sub_mem hm1 (allanachSplit1_mem v)
  have hmem2 : m₁ - allanachSplit1 v ∈ allanachM2 K m := by
    rw [hdiff]; exact (allanachM2 K m).sub_mem (allanachSplit2_mem v) hm2
  have hzero : m₁ - allanachSplit1 v = 0 :=
    (Submodule.disjoint_def.mp disjoint_allanachM1_allanachM2) _ hmem1 hmem2
  exact ⟨sub_eq_zero.mp hzero, (sub_eq_zero.mp (hdiff ▸ hzero)).symm⟩

/-- Pointwise unfolding of `partialSum`. -/
theorem partialSum_apply {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) (k : ℕ) :
    partialSum v k = ∑ i : Fin m, if i.1 ≤ k then v i else 0 := by
  rfl

/-- Pointwise unfolding of `allanachSplit1`. -/
theorem allanachSplit1_apply {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) (i : Fin m) :
    allanachSplit1 v i =
      if i.1 % 2 = 0 then (if i.1 + 1 < m then partialSum v i.1 else 0)
      else -partialSum v (i.1 - 1) := by
  rfl

/-- Pointwise unfolding of `allanachSplit2`. -/
theorem allanachSplit2_apply {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) (i : Fin m) :
    allanachSplit2 v i =
      if i.1 = 0 then 0
      else if i.1 % 2 = 1 then (if i.1 + 1 < m then partialSum v i.1 else 0)
      else -partialSum v (i.1 - 1) := by
  rfl

/-- `[Allanach:2019gwp]` rational chord parameterization
$\Phi(m_1, m_2) = (\sum_i m_{1,i} m_{2,i}^2)\, m_1 - (\sum_i m_{1,i}^2 m_{2,i})\, m_2$
of $V(\sum v_i, \sum v_i^3)$ for $m \ge 5$. -/
def allanachParam {R : Type*} [CommRing R] {m : ℕ} (m₁ m₂ : Fin m → R) : Fin m → R :=
  (∑ i : Fin m, m₁ i * m₂ i ^ 2) • m₁ - (∑ i : Fin m, m₁ i ^ 2 * m₂ i) • m₂

theorem allanachParam_def {R : Type*} [CommRing R] {m : ℕ} (m₁ m₂ : Fin m → R) :
    allanachParam m₁ m₂ =
      (∑ i : Fin m, m₁ i * m₂ i ^ 2) • m₁ - (∑ i : Fin m, m₁ i ^ 2 * m₂ i) • m₂ := by
  rfl

@[simp, grind =]
theorem allanachParam_apply {R : Type*} [CommRing R] {m : ℕ} (m₁ m₂ : Fin m → R) (i : Fin m) :
    allanachParam m₁ m₂ i =
      (∑ j : Fin m, m₁ j * m₂ j ^ 2) * m₁ i - (∑ j : Fin m, m₁ j ^ 2 * m₂ j) * m₂ i := by
  rfl

theorem sum_allanachParam_eq_zero {K : Type*} [Field K] {m : ℕ} {m₁ m₂ : Fin m → K}
    (hm1 : m₁ ∈ allanachM1 K m) (hm2 : m₂ ∈ allanachM2 K m) :
    ∑ i : Fin m, allanachParam m₁ m₂ i = 0 := by
  simp only [allanachParam_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_eq_zero_of_mem_allanachM1 hm1, sum_eq_zero_of_mem_allanachM2 hm2, mul_zero, sub_zero]

theorem sum_cube_allanachParam_eq_zero {K : Type*} [Field K] {m : ℕ} {m₁ m₂ : Fin m → K}
    (hm1 : m₁ ∈ allanachM1 K m) (hm2 : m₂ ∈ allanachM2 K m) :
    ∑ i : Fin m, allanachParam m₁ m₂ i ^ 3 = 0 := by
  set α : K := ∑ j : Fin m, m₁ j * m₂ j ^ 2
  set β : K := ∑ j : Fin m, m₁ j ^ 2 * m₂ j
  have h1 : ∑ i : Fin m, m₁ i ^ 3 = 0 := sum_cube_eq_zero_of_mem_allanachM1 hm1
  have h2 : ∑ i : Fin m, m₂ i ^ 3 = 0 := sum_cube_eq_zero_of_mem_allanachM2 hm2
  calc
    ∑ i : Fin m, allanachParam m₁ m₂ i ^ 3 =
        α ^ 3 * (∑ i, m₁ i ^ 3) - 3 * α ^ 2 * β * (∑ i, m₁ i ^ 2 * m₂ i) +
          3 * α * β ^ 2 * (∑ i, m₁ i * m₂ i ^ 2) - β ^ 3 * (∑ i, m₂ i ^ 3) := by
      simp only [allanachParam_apply, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := by rw [h1, h2]; change _ - 3 * α ^ 2 * β * β + 3 * α * β ^ 2 * α - _ = 0; ring

/-- Inverse recovery on $V(\sum v_i, \sum v_i^3)$: when $\sum v_i = 0$ and $\sum v_i^3 = 0$,
`allanachParam (allanachSplit1 v) (allanachSplit2 v) = (∑ m₁ m₂^2) • v`. -/
theorem allanachParam_allanachSplit_eq {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {v : Fin m → K} (hv1 : ∑ i : Fin m, v i = 0) (hv3 : ∑ i : Fin m, v i ^ 3 = 0) :
    allanachParam (allanachSplit1 v) (allanachSplit2 v) =
      (∑ i : Fin m, allanachSplit1 v i * allanachSplit2 v i ^ 2) • v := by
  set m₁ := allanachSplit1 v
  set m₂ := allanachSplit2 v
  have hm1 := allanachSplit1_mem v
  have hm2 := allanachSplit2_mem v
  have hv_eq : v = m₁ + m₂ := (allanachSplit_add_eq hv1).symm
  have hcube : 3 * (∑ i : Fin m, m₁ i ^ 2 * m₂ i + ∑ i : Fin m, m₁ i * m₂ i ^ 2) = 0 := by
    have heq : ∑ i : Fin m, (m₁ i + m₂ i) ^ 3 =
        (∑ i, m₁ i ^ 3) + 3 * (∑ i, m₁ i ^ 2 * m₂ i + ∑ i, m₁ i * m₂ i ^ 2) +
          ∑ i, m₂ i ^ 3 := by
      calc
        ∑ i : Fin m, (m₁ i + m₂ i) ^ 3 =
            ∑ i, (m₁ i ^ 3 + (3 * (m₁ i ^ 2 * m₂ i) + 3 * (m₁ i * m₂ i ^ 2)) + m₂ i ^ 3) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ i, m₁ i ^ 3) + 3 * (∑ i, m₁ i ^ 2 * m₂ i + ∑ i, m₁ i * m₂ i ^ 2) +
              ∑ i, m₂ i ^ 3 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    have hv3' : ∑ i : Fin m, (m₁ i + m₂ i) ^ 3 = 0 := by
      convert hv3 using 2
      simp [hv_eq]
    rw [hv3', sum_cube_eq_zero_of_mem_allanachM1 hm1,
      sum_cube_eq_zero_of_mem_allanachM2 hm2, zero_add, add_zero] at heq
    exact heq.symm
  have hrel : -(∑ i : Fin m, m₁ i ^ 2 * m₂ i) = ∑ i : Fin m, m₁ i * m₂ i ^ 2 := by
    have h0 := (mul_eq_zero.mp hcube).resolve_left (by norm_num : (3 : K) ≠ 0)
    linear_combination -h0
  ext i
  simp only [allanachParam_apply, Pi.smul_apply, smul_eq_mul, hv_eq, Pi.add_apply]
  linear_combination (m₂ i) * hrel

/-- Explicit non-vanishing Allanach parameter witness for every $m \ge 5$. -/
theorem exists_allanachParam_nonvanishing (K : Type*) [Field K] [CharZero K] {m : ℕ}
    (hm5 : 5 ≤ m) :
    ∃ m₁ ∈ allanachM1 K m, ∃ m₂ ∈ allanachM2 K m,
      (∑ i : Fin m, m₁ i * m₂ i ^ 2) ≠ 0 ∧ (∑ i : Fin m, m₁ i ^ 2 * m₂ i) ≠ 0 ∧
        allanachParam m₁ m₂ ≠ 0 := by
  let m₁ : Fin m → K := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
  let m₂ : Fin m → K := fun i ↦
    if i.1 = 1 then 2 else if i.1 = 2 then -2 else if i.1 = 3 then 1 else if i.1 = 4 then -1
    else 0
  have hm1 : m₁ ∈ allanachM1 K m := by
    rw [mem_allanachM1_iff]
    refine ⟨fun i hi hlt ↦ ?_, fun i hi heq ↦ ?_⟩
    · by_cases hi0 : i.1 = 0
      · simp [m₁, hi0]
      · have hi1 : i.1 ≠ 1 := by omega
        simp [m₁, hi0, hi1]
    · have hi0 : i.1 ≠ 0 := by omega
      have hi1 : i.1 ≠ 1 := by omega
      simp [m₁, hi0, hi1]
  have hm2 : m₂ ∈ allanachM2 K m := by
    rw [mem_allanachM2_iff]
    refine ⟨fun _ ↦ by simp [m₂], fun i hi hlt ↦ ?_, fun i hi heq ↦ ?_⟩
    · have hi0 : i.1 ≠ 0 := by omega
      by_cases hi1 : i.1 = 1
      · simp [m₂, hi1]
      · by_cases hi3 : i.1 = 3
        · simp [m₂, hi3]
        · have hne2 : i.1 + 1 ≠ 2 := by omega
          have hne3 : i.1 + 1 ≠ 3 := by omega
          have hne4 : i.1 + 1 ≠ 4 := by omega
          have hi2 : i.1 ≠ 2 := by omega
          have hi4 : i.1 ≠ 4 := by omega
          simp [m₂, hi0, hi1, hi2, hi3, hi4, hne2, hne3, hne4]
    · have hi1 : i.1 ≠ 1 := by omega
      have hi2 : i.1 ≠ 2 := by omega
      have hi3 : i.1 ≠ 3 := by omega
      have hi4 : i.1 ≠ 4 := by omega
      simp [m₂, hi1, hi2, hi3, hi4]
  have ha : ∑ i : Fin m, m₁ i * m₂ i ^ 2 = -4 := by
    have hfn : ∀ i : Fin m, m₁ i * m₂ i ^ 2 =
        if i = ⟨1, by omega⟩ then (-4 : K) else 0 := by
      intro i
      by_cases h0 : i.1 = 0
      · simp [m₁, m₂, h0, Fin.ext_iff]
      · by_cases h1 : i.1 = 1
        · simp [m₁, m₂, h1, Fin.ext_iff]; norm_num
        · simp [m₁, m₂, h0, h1, Fin.ext_iff]
    rw [Finset.sum_congr rfl fun i _ ↦ hfn i]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hb : ∑ i : Fin m, m₁ i ^ 2 * m₂ i = 2 := by
    have hfn : ∀ i : Fin m, m₁ i ^ 2 * m₂ i =
        if i = ⟨1, by omega⟩ then (2 : K) else 0 := by
      intro i
      by_cases h0 : i.1 = 0
      · simp [m₁, m₂, h0, Fin.ext_iff]
      · by_cases h1 : i.1 = 1
        · simp [m₁, m₂, h1, Fin.ext_iff]
        · simp [m₁, m₂, h0, h1, Fin.ext_iff]
    rw [Finset.sum_congr rfl fun i _ ↦ hfn i]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hne : allanachParam m₁ m₂ ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [allanachParam_apply, ha, hb, m₁, m₂, ↓reduceIte, mul_one,
      Pi.zero_apply] at h0
    norm_num at h0
  exact ⟨m₁, hm1, m₂, hm2, by rw [ha]; norm_num, by rw [hb]; norm_num, hne⟩

end AllanachParameterization

end ConeBaseCubic

end Papers.arxiv_2610_26092

end

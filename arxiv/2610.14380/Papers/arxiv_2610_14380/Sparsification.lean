module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huck Bennett, Minki Hhan, Zihan Li, and
   Noah Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density",
   arXiv:2610.14380 (2026-10-09), https://arxiv.org/abs/2610.14380. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14380.ChebyshevSparsification
public import Papers.arxiv_2610_14380.LpLattice

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.GCD
import Mathlib.NumberTheory.Bertrand

/-!
# Lattice Sparsification and Exact Locally Dense Construction

This module formalizes the lattice sparsification machinery from Section 2.6, Section 3, and
Appendix A of Bennett, Hhan, Li, and Stephens-Davidowitz, "Lattices with Large Kissing Number
from Local Density", arXiv:2610.14380 (2026-10-09).

## Main declarations

- `annoyingSet`, `annoyingCount`, `goodSet`, `goodCount`: the sets and counts $A(L, t, r)$ and
  $G(L, t, r)$ of short vectors in $L + \mathbb{Z} t$ and close vectors in $L$ at distance $r$
  from $t$, together with `annoyingCount_eq_openBallCount_of_two_smul_mem`.
- `exists_pos_zsmul_mem_and_isLattice_of_finite_annoyingSet`: finiteness of
  $A(L, t, r)$ implies $t$ has finite order modulo $L$ and $L + \mathbb{Z} t$ is a lattice
  (`lem:order-of-t`).
- `two_mul_sub_one_le_openBallCount_of_mem_smul`: short nonzero vector in $q L$
  forces $N_p^o(L, r) \ge 2 q - 1$ (`lem: short vec not in qL`).
- `le_openBallCount_of_sub_smul_mem_smul`: equal-norm dependent vectors modulo
  $q L$ force $N_p^o(L, r) \ge q$ (`lem: equal norm not independent`).
- `sparsifiedSublattice`, `shiftedTarget`, `sparsification_shift_bounds`: sparsification with a
  careful shift when $q \nmid s$ (`lem:sparsification-25`).

## Source correspondence

- Lemma A.1:
  `exists_pos_zsmul_mem_and_isLattice_of_finite_annoyingSet`
- Lemma A.3:
  `two_mul_sub_one_le_openBallCount_of_mem_smul`
- Lemma A.4:
  `le_openBallCount_of_sub_smul_mem_smul`
- Proposition 2.11:
  `sparsifiedSublattice`, `shiftedTarget`, `sparsification_shift_bounds`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14380

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators Pointwise

/-! ### Annoying and good vector counts -/

section AnnoyingAndGood

/-- The set of annoying vectors in `L + ℤ t` of $\ell_p$ norm strictly less than `r`. -/
def annoyingSet (p : ℝ) {m : ℕ} (L : Submodule ℤ (Fin m → ℝ)) (t : Fin m → ℝ)
    (r : ℝ) : Set (Fin m → ℝ) :=
  {w | (∃ y ∈ L, ∃ k : ℤ, w = y - k • t) ∧ lpNorm p w < r}

/-- The number `A(L, t, r)` of annoying vectors in `L + ℤ t` of $\ell_p$ norm `< r`. -/
noncomputable def annoyingCount (p : ℝ) {m : ℕ} (L : Submodule ℤ (Fin m → ℝ)) (t : Fin m → ℝ)
    (r : ℝ) : ℕ :=
  (annoyingSet p L t r).ncard

/-- The set of good vectors `v ∈ L` at $\ell_p$ distance exactly `r` from `t`. -/
def goodSet (p : ℝ) {m : ℕ} (L : Submodule ℤ (Fin m → ℝ)) (t : Fin m → ℝ)
    (r : ℝ) : Set (Fin m → ℝ) :=
  {v ∈ (L : Set (Fin m → ℝ)) | lpNorm p (v - t) = r}

/-- The number `G(L, t, r)` of lattice vectors `v ∈ L` with `lpNorm p (v - t) = r`. -/
noncomputable def goodCount (p : ℝ) {m : ℕ} (L : Submodule ℤ (Fin m → ℝ)) (t : Fin m → ℝ)
    (r : ℝ) : ℕ :=
  (goodSet p L t r).ncard

theorem annoyingSet_def (p : ℝ) {m : ℕ} (L : Submodule ℤ (Fin m → ℝ)) (t : Fin m → ℝ) (r : ℝ) :
    annoyingSet p L t r = {w | (∃ y ∈ L, ∃ k : ℤ, w = y - k • t) ∧ lpNorm p w < r} := by
  unfold annoyingSet; rfl

theorem annoyingCount_def (p : ℝ) {m : ℕ} (L : Submodule ℤ (Fin m → ℝ)) (t : Fin m → ℝ)
    (r : ℝ) : annoyingCount p L t r = (annoyingSet p L t r).ncard := by
  unfold annoyingCount; rfl

theorem goodSet_def (p : ℝ) {m : ℕ} (L : Submodule ℤ (Fin m → ℝ)) (t : Fin m → ℝ) (r : ℝ) :
    goodSet p L t r = {v ∈ (L : Set (Fin m → ℝ)) | lpNorm p (v - t) = r} := by
  unfold goodSet; rfl

theorem goodCount_def (p : ℝ) {m : ℕ} (L : Submodule ℤ (Fin m → ℝ)) (t : Fin m → ℝ) (r : ℝ) :
    goodCount p L t r = (goodSet p L t r).ncard := by
  unfold goodCount; rfl

theorem mem_annoyingSet {p : ℝ} {m : ℕ} {L : Submodule ℤ (Fin m → ℝ)} {t : Fin m → ℝ}
    {r : ℝ} {w : Fin m → ℝ} :
    w ∈ annoyingSet p L t r ↔ (∃ y ∈ L, ∃ k : ℤ, w = y - k • t) ∧ lpNorm p w < r := by
  unfold annoyingSet; rfl

theorem mem_goodSet {p : ℝ} {m : ℕ} {L : Submodule ℤ (Fin m → ℝ)} {t : Fin m → ℝ}
    {r : ℝ} {v : Fin m → ℝ} :
    v ∈ goodSet p L t r ↔ v ∈ L ∧ lpNorm p (v - t) = r := by
  unfold goodSet; rfl

/-- The zero vector belongs to `annoyingSet p L t r` whenever `0 < p` and `0 < r`. -/
theorem zero_mem_annoyingSet {p : ℝ} (hp : 0 < p) {m : ℕ} (L : Submodule ℤ (Fin m → ℝ))
    (t : Fin m → ℝ) {r : ℝ} (hr : 0 < r) : (0 : Fin m → ℝ) ∈ annoyingSet p L t r := by
  refine ⟨⟨0, L.zero_mem, 0, by simp⟩, ?_⟩
  simpa only [lpNorm_zero hp] using hr

/-- Whenever `annoyingSet p L t r` is finite and `0 < p`, `0 < r`, we have `1 ≤ annoyingCount`. -/
theorem one_le_annoyingCount {p : ℝ} (hp : 0 < p) {m : ℕ} {L : Submodule ℤ (Fin m → ℝ)}
    {t : Fin m → ℝ} {r : ℝ} (hr : 0 < r) (hfin : (annoyingSet p L t r).Finite) :
    1 ≤ annoyingCount p L t r := by
  rw [annoyingCount_def]
  exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr ⟨0, zero_mem_annoyingSet hp L t hr⟩)

/-- For a discrete lattice `L` and `1 ≤ p`, `goodSet p L t r` is finite. -/
theorem finite_goodSet {p : ℝ} (hp : 1 ≤ p) {m : ℕ} {L : Submodule ℤ (Fin m → ℝ)}
    (hL : IsLattice L) (t : Fin m → ℝ) (r : ℝ) : (goodSet p L t r).Finite :=
  (finite_inter_lpBall hp hL t r).subset fun _ hv ↦ ⟨hv.1, hv.2.le⟩

private theorem mem_sup_zspan_iff {m : ℕ} (L : Submodule ℤ (Fin m → ℝ)) (t w : Fin m → ℝ) :
    w ∈ L ⊔ Submodule.span ℤ {t} ↔ ∃ y ∈ L, ∃ k : ℤ, w = y - k • t := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, u, hu, rfl⟩
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨k, rfl⟩ := hu
    exact ⟨y, hy, -k, by rw [neg_smul, sub_neg_eq_add]⟩
  · rintro ⟨y, hy, k, rfl⟩
    refine ⟨y, hy, (-k) • t, Submodule.smul_mem _ (-k) (Submodule.subset_span rfl), ?_⟩
    rw [neg_smul, sub_eq_add_neg]

/-- `annoyingSet p L t r` is the open `ℓ_p`-ball of radius `r` in `L ⊔ Submodule.span ℤ {t}`. -/
theorem annoyingSet_eq_openBall_sup (p : ℝ) {m : ℕ} (L : Submodule ℤ (Fin m → ℝ))
    (t : Fin m → ℝ) (r : ℝ) :
    annoyingSet p L t r =
      {w ∈ ((L ⊔ Submodule.span ℤ {t} : Submodule ℤ (Fin m → ℝ)) : Set (Fin m → ℝ)) |
        lpNorm p w < r} := by
  ext w
  simp only [mem_annoyingSet, Set.mem_ofPred_eq, SetLike.mem_coe, mem_sup_zspan_iff]

/-- `annoyingCount p L t r` equals `openBallCount p (L ⊔ Submodule.span ℤ {t} : Set _) r`. -/
theorem annoyingCount_eq_openBallCount_sup (p : ℝ) {m : ℕ} (L : Submodule ℤ (Fin m → ℝ))
    (t : Fin m → ℝ) (r : ℝ) :
    annoyingCount p L t r =
      openBallCount p
        ((L ⊔ Submodule.span ℤ {t} : Submodule ℤ (Fin m → ℝ)) : Set (Fin m → ℝ)) r := by
  rw [annoyingCount_def, openBallCount_def, annoyingSet_eq_openBall_sup]

/-- When `(2 : ℤ) • t ∈ L` and `r ≤ distToLattice p t L`, the annoying set is finite and
`annoyingCount p L t r = openBallCount p (L : Set (Fin m → ℝ)) r`. -/
theorem annoyingCount_eq_openBallCount_of_two_smul_mem {p : ℝ} (hp : 1 ≤ p) {m : ℕ}
    {L : Submodule ℤ (Fin m → ℝ)} (hL : IsLattice L) {t : Fin m → ℝ}
    (h2t : (2 : ℤ) • t ∈ L) {r : ℝ} (hr : r ≤ distToLattice p t L) :
    (annoyingSet p L t r).Finite ∧
      annoyingCount p L t r = openBallCount p (L : Set (Fin m → ℝ)) r := by
  have hp0 : 0 < p := by linarith
  have hset : annoyingSet p L t r = {y ∈ (L : Set (Fin m → ℝ)) | lpNorm p y < r} := by
    ext w
    simp only [mem_annoyingSet, Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨y, hy, k, rfl⟩, hlt⟩
      rcases Int.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
      · refine ⟨?_, hlt⟩
        have hkt : k • t = q • ((2 : ℤ) • t) := by
          rw [hq, ← two_mul, mul_comm, mul_smul]
        rw [hkt]
        exact L.sub_mem hy (L.smul_mem q h2t)
      · have hkt : k • t = q • ((2 : ℤ) • t) + t := by
          rw [hq, add_smul, one_smul, mul_comm (2 : ℤ) q, mul_smul]
        let v := y - q • ((2 : ℤ) • t)
        have hvL : v ∈ L := L.sub_mem hy (L.smul_mem q h2t)
        have hveq : y - k • t = v - t := by simp only [v, hkt]; abel
        rw [hveq] at hlt
        have hle := distToLattice_le_lpNorm_sub p t hvL
        linarith
    · rintro ⟨hy, hlt⟩
      exact ⟨⟨w, hy, 0, by simp⟩, hlt⟩
  have hfin : (annoyingSet p L t r).Finite := by
    rw [hset]
    exact (finite_inter_lpBall_zero hp0 hL r).subset fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  refine ⟨hfin, ?_⟩
  rw [annoyingCount_def, openBallCount_def, hset]

end AnnoyingAndGood

/-! ### Appendix A technical lemmas -/

section AppendixALemmas

/-- If `L` is a discrete `ℤ`-submodule of `Fin m → ℝ` and `0 < z` with `z • t ∈ L`, then
`L ⊔ Submodule.span ℤ {t}` is also discrete (a lattice). -/
theorem isLattice_sup_zspan_of_pos_zsmul_mem {m : ℕ} {L : Submodule ℤ (Fin m → ℝ)}
    (hL : IsLattice L) {z : ℤ} (hz : 0 < z) {t : Fin m → ℝ} (hzt : z • t ∈ L) :
    IsLattice (L ⊔ Submodule.span ℤ {t}) := by
  have hdiscL : DiscreteTopology L := (isLattice_def L).mp hL
  let M := L ⊔ Submodule.span ℤ {t}
  have hmem : ∀ w ∈ M, z • w ∈ L := by
    intro w hw
    obtain ⟨y, hy, k, rfl⟩ := (mem_sup_zspan_iff L t w).mp hw
    have heq : z • (y - k • t) = z • y - k • (z • t) := by
      rw [smul_sub, smul_comm z k t]
    rw [heq]
    exact L.sub_mem (L.smul_mem z hy) (L.smul_mem k hzt)
  let f : M → L := fun w ↦ ⟨z • w.1, hmem w.1 w.2⟩
  have hf_cont : Continuous f :=
    (continuous_const_smul z |>.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ hw
    have hval : (z : ℝ) • w₁.1 = (z : ℝ) • w₂.1 := by
      simpa only [f, Subtype.mk.injEq, Int.cast_smul_eq_zsmul] using hw
    have hz0 : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz.ne'
    exact Subtype.ext (smul_right_injective (Fin m → ℝ) hz0 hval)
  exact (isLattice_def _).mpr (DiscreteTopology.of_continuous_injective hf_cont hf_inj)

/-- Order of `t` modulo `L` (`lem:order-of-t`): if `1 ≤ p`, `0 < r`, `IsLattice L`,
`t ∈ Submodule.span ℝ (L : Set (Fin m → ℝ))`, and `annoyingSet p L t r` is finite, then there
exists `z > 0` with `z • t ∈ L`, and `L ⊔ Submodule.span ℤ {t}` is a lattice. -/
theorem exists_pos_zsmul_mem_and_isLattice_of_finite_annoyingSet {p : ℝ} (hp : 1 ≤ p)
    {m : ℕ} {L : Submodule ℤ (Fin m → ℝ)} (hL : IsLattice L) {t : Fin m → ℝ}
    (ht : t ∈ Submodule.span ℝ (L : Set (Fin m → ℝ))) {r : ℝ} (hr : 0 < r)
    (hAfin : (annoyingSet p L t r).Finite) :
    (∃ z : ℤ, 0 < z ∧ z • t ∈ L) ∧ IsLattice (L ⊔ Submodule.span ℤ {t}) := by
  classical
  have hz : ∃ z : ℤ, 0 < z ∧ z • t ∈ L := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, one_pos, by rw [Subsingleton.elim t 0, smul_zero]; exact L.zero_mem⟩
    have hp0 : 0 < p := by linarith
    let V := Submodule.span ℝ (L : Set (Fin m → ℝ))
    let L0 : Submodule ℤ V := L.comap (V.subtype.restrictScalars ℤ)
    let eL : L0 ≃ₗ[ℤ] L :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, Submodule.subset_span y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hdiscL : DiscreteTopology L := (isLattice_def L).mp hL
    have hdisc0 : DiscreteTopology L0 :=
      DiscreteTopology.of_continuous_injective
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) eL.injective
    have hZL : IsZLattice ℝ L0 := ⟨by
      refine eq_top_iff.mpr fun v _ ↦ ?_
      have hmap : Submodule.map V.subtype (Submodule.span ℝ (L0 : Set V)) = V := by
        rw [Submodule.map_span]
        have hset : V.subtype '' (L0 : Set V) = (L : Set (Fin m → ℝ)) := by
          ext x
          exact ⟨fun ⟨_, hy, hx⟩ ↦ hx ▸ hy, fun hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
        rw [hset]
      have hmem : (v : Fin m → ℝ) ∈ Submodule.map V.subtype (Submodule.span ℝ (L0 : Set V)) :=
        hmap.symm ▸ v.2
      obtain ⟨w, hw, hwv⟩ := hmem
      exact (Subtype.ext hwv) ▸ hw⟩
    have hfin0 : Module.Finite ℤ L0 := ZLattice.module_finite ℝ L0
    have hfree0 : Module.Free ℤ L0 := ZLattice.module_free ℝ L0
    let bL0 := Module.Free.chooseBasis ℤ L0
    let bV := bL0.ofZLatticeBasis ℝ L0
    have hspan_bV : Submodule.span ℤ (Set.range bV) = L0 := bL0.ofZLatticeBasis_span ℝ
    let tV : V := ⟨t, ht⟩
    let x : ℕ → V := fun k ↦ ZSpan.fract bV ((k : ℤ) • tV)
    let v : ℕ → Fin m → ℝ := fun k ↦ (ZSpan.floor bV ((k : ℤ) • tV) : V).1
    have hvL : ∀ k, v k ∈ L := fun k ↦ by
      have hmem0 : (ZSpan.floor bV ((k : ℤ) • tV) : V) ∈ Submodule.span ℤ (Set.range bV) :=
        (ZSpan.floor bV ((k : ℤ) • tV)).2
      exact (SetLike.ext_iff.mp hspan_bV _).mp hmem0
    have hx_eq : ∀ k, (x k : Fin m → ℝ) = (k : ℤ) • t - v k := fun k ↦ by
      simp only [x, ZSpan.fract_apply, Submodule.coe_sub, AddSubgroupClass.coe_zsmul, v, tV]
    let C : ℝ := ∑ i, ‖bV i‖
    have hx_ball : ∀ k : ℕ, (x k : Fin m → ℝ) ∈ Metric.closedBall (0 : Fin m → ℝ) C := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (ZSpan.norm_fract_le bV ((k : ℤ) • tV)).trans le_rfl
    obtain ⟨u, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : Fin m → ℝ) C).tendsto_subseq hx_ball
    let ε : ℝ := r / ((m : ℝ) ^ (1 / p) + 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
    have hε_pos : 0 < ε := div_pos hr (by linarith)
    have hε_bound : (m : ℝ) ^ (1 / p) * ε < r := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / 2) (half_pos hε_pos)
    by_contra hno
    push Not at hno
    let f : ℕ → Fin m → ℝ := fun n ↦ (x (φ n) : Fin m → ℝ) - (x (φ n₀) : Fin m → ℝ)
    have hf_maps : Set.MapsTo f (Set.Ioi n₀) (annoyingSet p L t r) := by
      intro n hn
      have hle_n₀ : n₀ ≤ n := le_of_lt hn
      have hdist : ‖f n‖ < ε := by
        have hd1 : dist (x (φ n) : Fin m → ℝ) u < ε / 2 := hn₀ n hle_n₀
        have hd2 : dist (x (φ n₀) : Fin m → ℝ) u < ε / 2 := hn₀ n₀ le_rfl
        have htri : dist (x (φ n) : Fin m → ℝ) (x (φ n₀) : Fin m → ℝ) ≤
            dist (x (φ n) : Fin m → ℝ) u + dist u (x (φ n₀) : Fin m → ℝ) := dist_triangle _ u _
        rw [dist_comm u] at htri
        rw [← dist_eq_norm]
        linarith
      have hnorm : lpNorm p (f n) < r :=
        (lpNorm_le_mul_norm hp0 (f n)).trans_lt
          ((mul_lt_mul_of_pos_left hdist hm_pos).trans hε_bound)
      refine ⟨⟨v (φ n₀) - v (φ n), L.sub_mem (hvL _) (hvL _), (φ n₀ : ℤ) - (φ n : ℤ), ?_⟩, hnorm⟩
      simp only [f, hx_eq, sub_smul]
      abel
    obtain ⟨n₁, _, n₂, _, hne, heq⟩ :=
      Set.Infinite.exists_ne_map_eq_of_mapsTo (Set.Ioi_infinite n₀) hf_maps hAfin
    have hxeq : (x (φ n₁) : Fin m → ℝ) = (x (φ n₂) : Fin m → ℝ) := sub_left_inj.mp heq
    have hφ_ne : φ n₁ ≠ φ n₂ := fun h ↦ hne (hφ_mono.injective h)
    have hdiff_ne : (φ n₁ : ℤ) - (φ n₂ : ℤ) ≠ 0 := by omega
    have hmem_diff : ((φ n₁ : ℤ) - (φ n₂ : ℤ)) • t ∈ L := by
      have heq' : ((φ n₁ : ℤ) - (φ n₂ : ℤ)) • t = v (φ n₁) - v (φ n₂) := by
        have h1 := hx_eq (φ n₁)
        have h2 := hx_eq (φ n₂)
        rw [hxeq, h2] at h1
        rw [sub_smul]
        exact eq_sub_of_add_eq (by linear_combination -h1)
      rw [heq']
      exact L.sub_mem (hvL _) (hvL _)
    rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
    · have hneg : ((φ n₂ : ℤ) - (φ n₁ : ℤ)) • t ∈ L := by
        have heq_neg : ((φ n₂ : ℤ) - (φ n₁ : ℤ)) • t = -(((φ n₁ : ℤ) - (φ n₂ : ℤ)) • t) := by
          rw [← neg_smul, neg_sub]
        rw [heq_neg]
        exact L.neg_mem hmem_diff
      exact hno ((φ n₂ : ℤ) - (φ n₁ : ℤ)) (by omega) hneg
    · exact hno ((φ n₁ : ℤ) - (φ n₂ : ℤ)) (by omega) hmem_diff
  obtain ⟨z, hzpos, hzt⟩ := hz
  exact ⟨⟨z, hzpos, hzt⟩, isLattice_sup_zspan_of_pos_zsmul_mem hL hzpos hzt⟩

/-- Short nonzero vector in `q • L` (`lem: short vec not in qL`): if `y ∈ L`, `y ≠ 0`,
`1 ≤ q`, and `lpNorm p ((q : ℝ) • y) ≤ r`, then `2 * q - 1 ≤ openBallCount p (L : Set _) r`. -/
theorem two_mul_sub_one_le_openBallCount_of_mem_smul {p : ℝ} (hp : 1 ≤ p) {m q : ℕ}
    {L : Submodule ℤ (Fin m → ℝ)} (hL : IsLattice L) {r : ℝ} (hq : 1 ≤ q)
    {y : Fin m → ℝ} (hyL : y ∈ L) (hy0 : y ≠ 0) (hle : lpNorm p ((q : ℝ) • y) ≤ r) :
    2 * q - 1 ≤ openBallCount p (L : Set (Fin m → ℝ)) r := by
  have hp0 : 0 < p := by linarith
  have hy_pos : 0 < lpNorm p y := (lpNorm_pos_iff hp0).mpr hy0
  let h : ℤ := (q : ℤ) - 1
  let I : Finset ℤ := Finset.Icc (-h) h
  have hIcard : (I : Set ℤ).ncard = 2 * q - 1 := by
    rw [Set.ncard_coe_finset, Int.card_Icc]
    omega
  rw [openBallCount_def, ← hIcard]
  refine Set.ncard_le_ncard_of_injOn (fun k : ℤ ↦ k • y) ?_ ?_
    ((finite_inter_lpBall_zero hp0 hL r).subset fun _ hx ↦ ⟨hx.1, hx.2.le⟩)
  · intro k hk
    have hkI : -h ≤ k ∧ k ≤ h := Finset.mem_Icc.mp (Finset.mem_coe.mp hk)
    refine ⟨L.smul_mem k hyL, ?_⟩
    have hltq : |(k : ℝ)| < (q : ℝ) := by
      have hk_abs : |k| ≤ h := abs_le.mpr hkI
      have hk_real : |(k : ℝ)| ≤ (h : ℝ) := by exact_mod_cast hk_abs
      have hq_real : (h : ℝ) < (q : ℝ) := by
        simp only [h]; norm_cast; omega
      exact hk_real.trans_lt hq_real
    rw [lpNorm_zsmul hp0]
    have hmul : |(k : ℝ)| * lpNorm p y < (q : ℝ) * lpNorm p y :=
      mul_lt_mul_of_pos_right hltq hy_pos
    have hqnorm : (q : ℝ) * lpNorm p y = lpNorm p ((q : ℝ) • y) := by
      rw [lpNorm_smul hp0, abs_of_pos (Nat.cast_pos.mpr hq)]
    linarith
  · intro k₁ _ k₂ _ heq
    have hsub : ((k₁ - k₂ : ℤ) : ℝ) • y = 0 := by
      rw [Int.cast_smul_eq_zsmul, sub_smul, sub_eq_zero]
      exact heq
    rcases smul_eq_zero.mp hsub with h0 | hy0'
    · exact sub_eq_zero.mp (Int.cast_eq_zero.mp h0)
    · exact (hy0 hy0').elim

/-- Equal-norm vectors dependent modulo `q • L` (`lem: equal norm not independent`): for
`IsLattice L`, `1 ≤ p`, `0 < r`, `u ∈ L`, `lpNorm p v = r`, `lpNorm p u = r`, `v ≠ u`,
`v ≠ -u`, `3 ≤ q`, `Odd q`, if `∃ k : ℤ, ∃ w ∈ L, v = k • u + (q : ℤ) • w`, then
`q ≤ openBallCount p (L : Set (Fin m → ℝ)) r`. -/
theorem le_openBallCount_of_sub_smul_mem_smul {p : ℝ} (hp : 1 ≤ p) {m q : ℕ}
    {L : Submodule ℤ (Fin m → ℝ)} (hL : IsLattice L) {r : ℝ} (hr : 0 < r)
    {v u : Fin m → ℝ} (huL : u ∈ L) (hvr : lpNorm p v = r) (hur : lpNorm p u = r)
    (hvu : v ≠ u) (hvneg : v ≠ -u) (hq3 : 3 ≤ q) (hqOdd : Odd q)
    (hdep : ∃ k : ℤ, ∃ w ∈ L, v = k • u + (q : ℤ) • w) :
    q ≤ openBallCount p (L : Set (Fin m → ℝ)) r := by
  have hp0 : 0 < p := by linarith
  obtain ⟨k, w, hwL, hvw⟩ := hdep
  obtain ⟨h, hqh⟩ := hqOdd
  have hq_int : (q : ℤ) = 2 * (h : ℤ) + 1 := by omega
  have hqpos : 0 < (q : ℤ) := by omega
  have hqposR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let I : Finset ℤ := Finset.Icc (-(h : ℤ)) (h : ℤ)
  have hIcard : (I : Set ℤ).ncard = q := by
    rw [Set.ncard_coe_finset, Int.card_Icc]
    omega
  let b : ℤ → ℤ := fun a ↦ (-a * k + (h : ℤ)) % (q : ℤ) - (h : ℤ)
  let c : ℤ → ℤ := fun a ↦ -((-a * k + (h : ℤ)) / (q : ℤ))
  have hb_bound : ∀ a : ℤ, -(h : ℤ) ≤ b a ∧ b a ≤ (h : ℤ) := fun a ↦ by
    have h0 := Int.emod_nonneg (-a * k + (h : ℤ)) hqpos.ne'
    have h1 := Int.emod_lt_of_pos (-a * k + (h : ℤ)) hqpos
    dsimp only [b]
    omega
  have hbc : ∀ a : ℤ, b a = -a * k + c a * (q : ℤ) := fun a ↦ by
    have hdiv := Int.mul_ediv_add_emod (-a * k + (h : ℤ)) (q : ℤ)
    dsimp only [b, c]
    linarith
  let s : ℤ → Fin m → ℝ := fun a ↦ a • w + c a • u
  have hs_q : ∀ a : ℤ, (q : ℤ) • s a = a • v + b a • u := fun a ↦ by
    calc (q : ℤ) • s a
        = a • ((q : ℤ) • w) + (c a * (q : ℤ)) • u := by
            simp only [s, smul_add, smul_comm (q : ℤ) a w, ← mul_smul, mul_comm (q : ℤ) (c a)]
      _ = a • (v - k • u) + (b a + a * k) • u := by
            rw [eq_sub_of_add_eq' hvw.symm, hbc a]; ring_nf
      _ = a • v + b a • u := by
            rw [smul_sub, ← mul_smul, add_smul, mul_smul]; abel
  rw [openBallCount_def, ← hIcard]
  refine Set.ncard_le_ncard_of_injOn s ?_ ?_
    ((finite_inter_lpBall_zero hp0 hL r).subset fun _ hx ↦ ⟨hx.1, hx.2.le⟩)
  · intro a ha
    have haI : -(h : ℤ) ≤ a ∧ a ≤ (h : ℤ) := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
    refine ⟨L.add_mem (L.smul_mem a hwL) (L.smul_mem (c a) huL), ?_⟩
    have htri : (q : ℝ) * lpNorm p (s a) ≤ (|(a : ℝ)| + |(b a : ℝ)|) * r := by
      have h1 : (q : ℝ) * lpNorm p (s a) = lpNorm p ((q : ℤ) • s a) := by
        rw [lpNorm_zsmul hp0, Int.cast_natCast, abs_of_pos hqposR]
      rw [h1, hs_q a]
      calc lpNorm p (a • v + b a • u)
          ≤ lpNorm p (a • v) + lpNorm p (b a • u) := lpNorm_add_le hp _ _
        _ = |(a : ℝ)| * lpNorm p v + |(b a : ℝ)| * lpNorm p u := by
            rw [lpNorm_zsmul hp0, lpNorm_zsmul hp0]
        _ = (|(a : ℝ)| + |(b a : ℝ)|) * r := by rw [hvr, hur]; ring
    have ha_le : |(a : ℝ)| ≤ (h : ℝ) := by exact_mod_cast abs_le.mpr haI
    have hb_le : |(b a : ℝ)| ≤ (h : ℝ) := by exact_mod_cast abs_le.mpr (hb_bound a)
    have hsum_lt : |(a : ℝ)| + |(b a : ℝ)| < (q : ℝ) := by
      have hqR : (q : ℝ) = 2 * (h : ℝ) + 1 := by exact_mod_cast hq_int
      linarith
    have hmul_lt : (|(a : ℝ)| + |(b a : ℝ)|) * r < (q : ℝ) * r :=
      mul_lt_mul_of_pos_right hsum_lt hr
    nlinarith
  · intro a₁ _ a₂ _ heq
    have hqeq : a₁ • v + b a₁ • u = a₂ • v + b a₂ • u := by
      rw [← hs_q a₁, ← hs_q a₂, heq]
    have hdiff : ((a₁ - a₂ : ℤ) : ℝ) • v = ((b a₂ - b a₁ : ℤ) : ℝ) • u := by
      rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, sub_smul, sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by linear_combination hqeq)
    have hnorm : |((a₁ - a₂ : ℤ) : ℝ)| = |((b a₂ - b a₁ : ℤ) : ℝ)| := by
      have h := congr_arg (lpNorm p) hdiff
      rw [lpNorm_smul hp0, lpNorm_smul hp0, hvr, hur] at h
      exact mul_right_cancel₀ hr.ne' h
    by_contra hne
    have hnz : ((a₁ - a₂ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
    rcases abs_eq_abs.mp hnorm with heq' | heq'
    · rw [← heq'] at hdiff
      exact hvu (smul_right_injective (Fin m → ℝ) hnz hdiff)
    · have hba : ((b a₂ - b a₁ : ℤ) : ℝ) = -((a₁ - a₂ : ℤ) : ℝ) := by linarith
      rw [hba, neg_smul, ← smul_neg] at hdiff
      exact hvneg (smul_right_injective (Fin m → ℝ) hnz hdiff)

end AppendixALemmas

/-! ### Proposition 2.11: Sparsification with a careful shift -/

section SparsificationProp

/-- The sparsified sublattice `L' = {B x : x ∈ ℤ^n, ⟨x, a⟩ ≡ 0 (mod q)}` for a basis matrix `B`
and dual vector `a : Fin n → ZMod q`. -/
def sparsifiedSublattice {m n q : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (a : Fin n → ZMod q) :
    Submodule ℤ (Fin m → ℝ) where
  carrier := {v | ∃ x : Fin n → ℤ,
    B *ᵥ (fun j ↦ (x j : ℝ)) = v ∧ dotProduct (fun j ↦ (x j : ZMod q)) a = 0}
  zero_mem' := ⟨0, by simp only [Pi.zero_apply, Int.cast_zero]; exact Matrix.mulVec_zero B, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x₁, rfl, h₁⟩ ⟨x₂, rfl, h₂⟩
    refine ⟨x₁ + x₂, ?_, ?_⟩
    · simp only [Pi.add_apply, Int.cast_add]
      exact Matrix.mulVec_add B _ _
    · simp only [Pi.add_apply, Int.cast_add]
      change dotProduct ((fun j ↦ (x₁ j : ZMod q)) + (fun j ↦ (x₂ j : ZMod q))) a = 0
      rw [add_dotProduct, h₁, h₂, add_zero]
  smul_mem' := by
    rintro c _ ⟨x, rfl, h⟩
    refine ⟨c • x, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, ← Int.cast_smul_eq_zsmul ℝ]
      exact Matrix.mulVec_smul B (c : ℝ) _
    · simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
      change dotProduct ((c : ZMod q) • (fun j ↦ (x j : ZMod q))) a = 0
      rw [smul_dotProduct, h, smul_zero]

/-- The shifted target vector `t' = t - B z` for an integer coordinate vector `z : Fin n → ℤ`. -/
def shiftedTarget {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (t : Fin m → ℝ) (z : Fin n → ℤ) :
    Fin m → ℝ :=
  t - B *ᵥ (fun j ↦ (z j : ℝ))

theorem shiftedTarget_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (t : Fin m → ℝ)
    (z : Fin n → ℤ) :
    shiftedTarget B t z = t - B *ᵥ (fun j ↦ (z j : ℝ)) := by
  unfold shiftedTarget; rfl

theorem mem_sparsifiedSublattice_iff {m n q : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    {a : Fin n → ZMod q} {v : Fin m → ℝ} :
    v ∈ sparsifiedSublattice B a ↔
      ∃ x : Fin n → ℤ,
        B *ᵥ (fun j ↦ (x j : ℝ)) = v ∧ dotProduct (fun j ↦ (x j : ZMod q)) a = 0 := by
  unfold sparsifiedSublattice; rfl

theorem sparsifiedSublattice_le_colLattice {m n q : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin n → ZMod q) : sparsifiedSublattice B a ≤ colLatticeSubmodule B := by
  rintro v ⟨x, rfl, _⟩
  exact (mem_colLatticeSubmodule_iff B _).mpr ⟨x, rfl⟩

private lemma mulVec_intCast_injective {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ (fun j : Fin n ↦ B.col j)) :
    Function.Injective (fun x : Fin n → ℤ ↦ B *ᵥ (fun j ↦ (x j : ℝ))) := by
  intro x₁ x₂ heq
  dsimp only at heq
  have h0 : B *ᵥ (fun j ↦ ((x₁ j - x₂ j : ℤ) : ℝ)) = 0 := by
    have : (fun j ↦ ((x₁ j - x₂ j : ℤ) : ℝ)) =
        (fun j ↦ (x₁ j : ℝ)) - (fun j ↦ (x₂ j : ℝ)) := by funext j; simp
    rw [this, Matrix.mulVec_sub, heq, sub_self]
  have hsum : ∑ j : Fin n, ((x₁ j - x₂ j : ℤ) : ℝ) • B.col j = 0 := by
    ext i
    have hi := congr_fun h0 i
    simpa [Matrix.mulVec, dotProduct, Matrix.col, mul_comm] using hi
  have hlin := Fintype.linearIndependent_iff.mp hB _ hsum
  funext j
  exact sub_eq_zero.mp (Int.cast_eq_zero.mp (hlin j))

private lemma mulVec_mem_sparsifiedSublattice_iff {m n q : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ (fun j : Fin n ↦ B.col j)) (a : Fin n → ZMod q) (x : Fin n → ℤ) :
    B *ᵥ (fun j ↦ (x j : ℝ)) ∈ sparsifiedSublattice B a ↔
      dotProduct (fun j ↦ (x j : ZMod q)) a = 0 := by
  constructor
  · rintro ⟨x', hx', hdot⟩
    rwa [mulVec_intCast_injective hB hx'] at hdot
  · intro hdot
    exact ⟨x, rfl, hdot⟩

/-- `sparsifiedSublattice B a` is always a rank-`n` sublattice of `colLatticeSubmodule B`
whenever `B` has `ℝ`-linearly independent columns and `0 < q`. -/
theorem isRankLattice_sparsifiedSublattice {m n q : ℕ} (hq : 0 < q)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : LinearIndependent ℝ (fun j : Fin n ↦ B.col j))
    (a : Fin n → ZMod q) :
    IsRankLattice n (sparsifiedSublattice B a) := by
  have hL : IsRankLattice n (colLatticeSubmodule B) := isRankLattice_colLatticeSubmodule hB
  have hle : sparsifiedSublattice B a ≤ colLatticeSubmodule B :=
    sparsifiedSublattice_le_colLattice B a
  have hdiscL : DiscreteTopology (colLatticeSubmodule B) :=
    (isLattice_def _).mp (IsRankLattice.isLattice hL)
  have hdisc : DiscreteTopology (sparsifiedSublattice B a) :=
    DiscreteTopology.of_continuous_injective
      (continuous_subtype_val.subtype_mk fun v ↦ hle v.2)
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  have hfinL : Module.Finite ℤ (colLatticeSubmodule B) := inferInstance
  have hfreeL : Module.Free ℤ (colLatticeSubmodule B) := inferInstance
  have hle_rank : Module.finrank ℤ (sparsifiedSublattice B a) ≤ n := by
    have h1 := LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle)
    rwa [hL.finrank_eq] at h1
  have hqL : ((q : ℤ) • colLatticeSubmodule B) ≤ sparsifiedSublattice B a := by
    rintro v ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := (mem_colLatticeSubmodule_iff B y).mp hy
    refine ⟨(q : ℤ) • x, ?_, ?_⟩
    · have h1 : (fun j ↦ (((q : ℤ) • x) j : ℝ)) = (q : ℝ) • (fun j ↦ (x j : ℝ)) := by
        funext j; simp
      rw [h1, Matrix.mulVec_smul]
      change (q : ℝ) • (B *ᵥ fun j ↦ (x j : ℝ)) = (q : ℤ) • (B *ᵥ fun j ↦ (x j : ℝ))
      rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
    · simp
  have hq_inj : Function.Injective (fun y : colLatticeSubmodule B ↦
      (⟨(q : ℤ) • y.1, hqL ⟨y.1, y.2, rfl⟩⟩ : sparsifiedSublattice B a)) := by
    intro y₁ y₂ h
    have hval : (q : ℝ) • y₁.1 = (q : ℝ) • y₂.1 := by
      have := congr_arg Subtype.val h
      simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] using this
    exact Subtype.ext (smul_right_injective (Fin m → ℝ) (Nat.cast_ne_zero.mpr hq.ne') hval)
  let f : colLatticeSubmodule B →ₗ[ℤ] sparsifiedSublattice B a :=
    { toFun := fun y ↦ ⟨(q : ℤ) • y.1, hqL ⟨y.1, y.2, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (smul_add (q : ℤ) _ _)
      map_smul' := fun c _ ↦ Subtype.ext (smul_comm (q : ℤ) c _) }
  have hge_rank : n ≤ Module.finrank ℤ (sparsifiedSublattice B a) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective (f := f) hq_inj
    rwa [hL.finrank_eq] at h1
  exact (isRankLattice_def _ _).mpr ⟨hdisc, le_antisymm hle_rank hge_rank⟩

private lemma zsmul_mem_of_coprime {m : ℕ} {M : Submodule ℤ (Fin m → ℝ)} {q s : ℕ}
    (hcop : Nat.Coprime s q) {w : Fin m → ℝ} (hw : w ∈ M)
    (hsw : ∃ y ∈ M, (s : ℤ) • w = (q : ℤ) • y) :
    ∃ u ∈ M, w = (q : ℤ) • u := by
  obtain ⟨y, hy, hsy⟩ := hsw
  have hbez : (Nat.gcdA s q : ℤ) * (s : ℤ) + (Nat.gcdB s q : ℤ) * (q : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab s q
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    linarith
  refine ⟨Nat.gcdA s q • y + Nat.gcdB s q • w,
    M.add_mem (M.smul_mem _ hy) (M.smul_mem _ hw), ?_⟩
  calc w = (1 : ℤ) • w := (one_smul ℤ w).symm
    _ = (Nat.gcdA s q * (s : ℤ) + Nat.gcdB s q * (q : ℤ)) • w := by rw [hbez]
    _ = Nat.gcdA s q • ((s : ℤ) • w) + (q : ℤ) • (Nat.gcdB s q • w) := by
        rw [add_smul, mul_smul, mul_smul, smul_comm (Nat.gcdB s q) (q : ℤ)]
    _ = Nat.gcdA s q • ((q : ℤ) • y) + (q : ℤ) • (Nat.gcdB s q • w) := by rw [hsy]
    _ = (q : ℤ) • (Nat.gcdA s q • y + Nat.gcdB s q • w) := by
        rw [smul_add, smul_comm (q : ℤ) (Nat.gcdA s q)]

private lemma mem_zsmul_of_mem_colLattice_mod_q {m n q : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    {M : Submodule ℤ (Fin m → ℝ)} (hLM : colLatticeSubmodule B ≤ M) {x : Fin n → ℤ}
    (hx0 : (fun j ↦ (x j : ZMod q)) = 0) :
    ∃ y ∈ M, B *ᵥ (fun j ↦ (x j : ℝ)) = (q : ℤ) • y := by
  have hdvd : ∀ j : Fin n, (q : ℤ) ∣ x j := fun j ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x j) q).mp (congr_fun hx0 j)
  let x' : Fin n → ℤ := fun j ↦ (hdvd j).choose
  have hx' : ∀ j, x j = (q : ℤ) * x' j := fun j ↦ (hdvd j).choose_spec
  refine ⟨B *ᵥ (fun j ↦ (x' j : ℝ)), hLM ((mem_colLatticeSubmodule_iff B _).mpr ⟨x', rfl⟩), ?_⟩
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp [hx' j]

/-- **Proposition 2.11 (`lem:sparsification-25`, Sparsification with a careful shift)**:
given a rank-`n` lattice `L = colLatticeSubmodule B` (`B` having `ℝ`-linearly independent columns),
`t ∈ span_ℝ(L) \ L`, `r > 0` with finite `A = annoyingCount p L t r` and `G = goodCount p L t r`,
an odd prime `q > A`, the minimal order `s ≥ 2` with `s • t = B d`, `q ∤ s`, and `z = sStar • d`
with `s * sStar ≡ 1 (mod q)`, for `a` sampled uniformly from `(ZMod q)^n`:
1. `L'(a)` is a rank-`n` sublattice and `L'(a) + ℤ t'` is a lattice,
2. `Pr[minDist p (L'(a) + ℤ t') < r] ≤ (A - 1) / q`,
3. for every `0 < δ`, `Pr[closedBallCount p (L'(a) - t') r ≤ (1 - δ) G / q] ≤ C q / (δ^2 G)`
   (strictly `<` when `0 < G`), with `C = 1` if `2 < s` and `C = 2` if `s = 2`. -/
theorem sparsification_shift_bounds {p : ℝ} (hp : 1 ≤ p) {m n q s : ℕ} [Fact q.Prime]
    (hqOdd : Odd q) {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ (fun j : Fin n ↦ B.col j))
    {t : Fin m → ℝ} (ht_not : t ∉ colLatticeSubmodule B) {r : ℝ} (hr : 0 < r)
    (hAfin : (annoyingSet p (colLatticeSubmodule B) t r).Finite)
    (hqA : annoyingCount p (colLatticeSubmodule B) t r < q)
    (hs_pos : 0 < s) (hs_min : ∀ z : ℕ, 0 < z → (z : ℤ) • t ∈ colLatticeSubmodule B → s ≤ z)
    {d : Fin n → ℤ} (hd : B *ᵥ (fun j ↦ (d j : ℝ)) = (s : ℤ) • t)
    (hndvd : ¬ q ∣ s) {sStar : ℤ} (hsStar : ((s : ℤ) * sStar : ZMod q) = 1) :
    let L := colLatticeSubmodule B
    let z : Fin n → ℤ := sStar • d
    let t' := shiftedTarget B t z
    let L' := fun a : Fin n → ZMod q ↦ sparsifiedSublattice B a
    let A := annoyingCount p L t r
    let G := goodCount p L t r
    let μ := uniformZModMeasure q n
    (∀ a : Fin n → ZMod q, IsRankLattice n (L' a) ∧ IsLattice (L' a ⊔ Submodule.span ℤ {t'})) ∧
    μ.real {a | minDist p (L' a ⊔ Submodule.span ℤ {t'}) < r} ≤ ((A : ℝ) - 1) / (q : ℝ) ∧
    (∀ δ : ℝ, 0 < δ → 0 < G →
      μ.real {a | (closedBallCount p ((fun v ↦ v - t') '' (L' a : Set (Fin m → ℝ))) r : ℝ) ≤
        (1 - δ) * (G : ℝ) / (q : ℝ)} <
        ((if s = 2 then (2 : ℝ) else 1) * (q : ℝ)) / (δ ^ 2 * (G : ℝ))) := by
  classical
  have hp0 : 0 < p := by linarith
  have hqPrime : q.Prime := Fact.out
  have hqpos : 0 < q := hqPrime.pos
  have hqposR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
  have hq3 : 3 ≤ q := by
    have h2 := hqPrime.two_le
    obtain ⟨k, hk⟩ := hqOdd
    omega
  have hs_ge2 : 2 ≤ s := by
    by_contra hlt
    have hs1 : s = 1 := by omega
    subst hs1
    rw [Nat.cast_one, one_smul] at hd
    exact ht_not ((mem_colLatticeSubmodule_iff B t).mpr ⟨d, hd⟩)
  have hcop : Nat.Coprime s q := (hqPrime.coprime_iff_not_dvd.mpr hndvd).symm
  set L := colLatticeSubmodule B
  set z : Fin n → ℤ := sStar • d
  set t' := shiftedTarget B t z
  set L' : (Fin n → ZMod q) → Submodule ℤ (Fin m → ℝ) := fun a ↦ sparsifiedSublattice B a
  set M := L ⊔ Submodule.span ℤ {t}
  set A := annoyingCount p L t r
  set G := goodCount p L t r
  set μ := uniformZModMeasure q n
  have hL_rank : IsRankLattice n L := isRankLattice_colLatticeSubmodule hB
  have hstL : (s : ℤ) • t ∈ L := (mem_colLatticeSubmodule_iff B _).mpr ⟨d, hd⟩
  have hM_lat : IsLattice M := isLattice_sup_zspan_of_pos_zsmul_mem hL_rank.isLattice
    (Nat.cast_pos.mpr hs_pos) hstL
  have hA_eq_M : A = openBallCount p (M : Set (Fin m → ℝ)) r :=
    annoyingCount_eq_openBallCount_sup p L t r
  have hLM : L ≤ M := le_sup_left
  have htM : t ∈ M := (le_sup_right : Submodule.span ℤ {t} ≤ M) (Submodule.subset_span rfl)
  have hst'_mem : ∀ a : Fin n → ZMod q, (s : ℤ) • t' ∈ L' a := fun a ↦ by
    have heq : (s : ℤ) • t' = B *ᵥ (fun j ↦ ((d - (s : ℤ) • z) j : ℝ)) := by
      have hsub : B *ᵥ (fun j ↦ ((d - (s : ℤ) • z) j : ℝ)) =
          B *ᵥ (fun j ↦ (d j : ℝ)) - (s : ℝ) • (B *ᵥ (fun j ↦ (z j : ℝ))) := by
        rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
        congr 1; funext j; simp
      rw [hsub, hd, ← Int.cast_smul_eq_zsmul ℝ (s : ℤ) t, Int.cast_natCast,
        ← Int.cast_smul_eq_zsmul ℝ (s : ℤ) t', Int.cast_natCast]
      exact smul_sub (s : ℝ) t (B *ᵥ (fun j ↦ (z j : ℝ)))
    rw [heq, mulVec_mem_sparsifiedSublattice_iff hB]
    have hzero : (fun j ↦ (((d - (s : ℤ) • z) j : ℤ) : ZMod q)) = 0 := by
      funext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, z, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast]
      have hmul : (s : ZMod q) * (sStar : ZMod q) = 1 := by simpa using hsStar
      calc (d j : ZMod q) - (s : ZMod q) * ((sStar : ZMod q) * (d j : ZMod q))
          = (1 - (s : ZMod q) * (sStar : ZMod q)) * (d j : ZMod q) := by ring
        _ = 0 := by rw [hmul, sub_self, zero_mul]
    rw [hzero, zero_dotProduct]
  have hPart0 : ∀ a : Fin n → ZMod q,
      IsRankLattice n (L' a) ∧ IsLattice (L' a ⊔ Submodule.span ℤ {t'}) := fun a ↦ by
    have hL' : IsRankLattice n (L' a) := isRankLattice_sparsifiedSublattice hqpos hB a
    exact ⟨hL', isLattice_sup_zspan_of_pos_zsmul_mem hL'.isLattice
      (Nat.cast_pos.mpr hs_pos) (hst'_mem a)⟩
  have hM'_le_M : ∀ a : Fin n → ZMod q, L' a ⊔ Submodule.span ℤ {t'} ≤ M := fun a ↦ by
    refine sup_le ((sparsifiedSublattice_le_colLattice B a).trans hLM) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    have hBzL : B *ᵥ (fun j ↦ (z j : ℝ)) ∈ L := (mem_colLatticeSubmodule_iff B _).mpr ⟨z, rfl⟩
    exact M.sub_mem htM (hLM hBzL)
  have hord_eq : ∀ k : ℤ, k • t ∈ L → (s : ℤ) ∣ k := fun k hk ↦ by
    have hmod_mem : (k % (s : ℤ)) • t ∈ L := by
      have hdiv := Int.mul_ediv_add_emod k (s : ℤ)
      have heq : (k % (s : ℤ)) • t = k • t - (k / (s : ℤ)) • ((s : ℤ) • t) := by
        rw [← mul_smul, ← sub_smul]
        congr 1; linarith
      rw [heq]
      exact L.sub_mem hk (L.smul_mem _ hstL)
    have hrem_nn : 0 ≤ k % (s : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hs_pos.ne')
    have hrem_lt : k % (s : ℤ) < (s : ℤ) := Int.emod_lt_of_pos k (Nat.cast_pos.mpr hs_pos)
    have hrem0 : k % (s : ℤ) = 0 := by
      by_contra hne
      have hpos_nat : 0 < (k % (s : ℤ)).toNat := by omega
      have hmem_nat : (((k % (s : ℤ)).toNat : ℤ) • t) ∈ L := by
        rwa [Int.toNat_of_nonneg hrem_nn]
      have hge := hs_min (k % (s : ℤ)).toNat hpos_nat hmem_nat
      omega
    exact Int.dvd_of_emod_eq_zero hrem0
  have hPart1 :
      μ.real {a | minDist p (L' a ⊔ Submodule.span ℤ {t'}) < r} ≤ ((A : ℝ) - 1) / (q : ℝ) := by
    let A2 : Set (Fin m → ℝ) := annoyingSet p L t r \ {0}
    have hA2_fin : A2.Finite := hAfin.sdiff
    have h0_mem : (0 : Fin m → ℝ) ∈ annoyingSet p L t r := zero_mem_annoyingSet hp0 L t hr
    have hA2_card : A2.ncard + 1 = A := by
      change A2.ncard + 1 = (annoyingSet p L t r).ncard
      exact Set.ncard_sdiff_singleton_add_one h0_mem hAfin
    have hsub_union : {a : Fin n → ZMod q | minDist p (L' a ⊔ Submodule.span ℤ {t'}) < r} ⊆
        ⋃ w ∈ hA2_fin.toFinset, {a : Fin n → ZMod q | w ∈ L' a ⊔ Submodule.span ℤ {t'}} := by
      intro a ha
      have hM'lat : IsLattice (L' a ⊔ Submodule.span ℤ {t'}) := (hPart0 a).2
      have hM'ne : L' a ⊔ Submodule.span ℤ {t'} ≠ ⊥ := by
        have hL'ne : L' a ≠ ⊥ := (hPart0 a).1.ne_bot (by
          by_contra hn0
          have h0 : n = 0 := by omega
          subst h0
          exact ht_not (by
            have hLbot : L = ⊥ := by
              rw [eq_bot_iff]; rintro v hv
              obtain ⟨x, rfl⟩ := (mem_colLatticeSubmodule_iff B v).mp hv
              simp [Matrix.mulVec_empty]
            have : (s : ℤ) • t = 0 := by rwa [hLbot, Submodule.mem_bot] at hstL
            have ht0 : t = 0 := by
              have hR : (s : ℝ) • t = 0 := by
                rwa [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at this
              exact (smul_eq_zero.mp hR).resolve_left (Nat.cast_ne_zero.mpr hs_pos.ne')
            rw [ht0]; exact L.zero_mem))
        exact fun hbot ↦ hL'ne (le_bot_iff.mp (le_sup_left.trans hbot.le))
      obtain ⟨w, hwM', hw0, hwnorm⟩ := exists_mem_lpNorm_eq_minDist hp0 hM'lat hM'ne
      have hwM : w ∈ M := hM'_le_M a hwM'
      have hlt : lpNorm p w < r := hwnorm.trans_lt ha
      have hwA2 : w ∈ A2 := ⟨(annoyingSet_eq_openBall_sup p L t r).symm ▸ ⟨hwM, hlt⟩, hw0⟩
      exact Set.mem_biUnion (hA2_fin.mem_toFinset.mpr hwA2) hwM'
    have hprob_w : ∀ w ∈ hA2_fin.toFinset,
        μ.real {a : Fin n → ZMod q | w ∈ L' a ⊔ Submodule.span ℤ {t'}} = 1 / (q : ℝ) := by
      intro w hwS
      have hwA2 : w ∈ A2 := hA2_fin.mem_toFinset.mp hwS
      have hw0 : w ≠ 0 := hwA2.2
      have hwnorm : lpNorm p w < r := hwA2.1.2
      obtain ⟨y0, hy0L, k0, hw_eq0⟩ := hwA2.1.1
      let k : ℤ := k0 % (s : ℤ)
      have hk_nn : 0 ≤ k := Int.emod_nonneg k0 (Int.natCast_ne_zero.mpr hs_pos.ne')
      have hk_lt : k < (s : ℤ) := Int.emod_lt_of_pos k0 (Nat.cast_pos.mpr hs_pos)
      let y : Fin m → ℝ := y0 - (k0 / (s : ℤ)) • ((s : ℤ) • t)
      have hyL : y ∈ L := L.sub_mem hy0L (L.smul_mem _ hstL)
      have hw_eq : w = y - k • t := by
        have hdiv := Int.mul_ediv_add_emod k0 (s : ℤ)
        rw [hw_eq0]
        dsimp only [y, k]
        rw [← mul_smul, sub_sub, ← add_smul]
        congr 2; linarith
      obtain ⟨x, hx_eq⟩ := (mem_colLatticeSubmodule_iff B y).mp hyL
      have hmem_iff : ∀ a : Fin n → ZMod q,
          w ∈ L' a ⊔ Submodule.span ℤ {t'} ↔
            dotProduct (fun j ↦ (((s : ℤ) • x - k • d) j : ZMod q)) a = 0 := fun a ↦ by
        have hw_shift : w = B *ᵥ (fun j ↦ ((x - k • z) j : ℝ)) - k • t' := by
          have hsub : B *ᵥ (fun j ↦ ((x - k • z) j : ℝ)) =
              B *ᵥ (fun j ↦ (x j : ℝ)) - (k : ℝ) • (B *ᵥ (fun j ↦ (z j : ℝ))) := by
            rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
            congr 1; funext j; simp
          rw [hsub, Int.cast_smul_eq_zsmul ℝ, hx_eq, hw_eq]
          change y - k • t = y - k • (B *ᵥ fun j ↦ (z j : ℝ)) -
            k • (t - B *ᵥ fun j ↦ (z j : ℝ))
          rw [smul_sub]; abel
        have hstep1 : w ∈ L' a ⊔ Submodule.span ℤ {t'} ↔
            B *ᵥ (fun j ↦ ((x - k • z) j : ℝ)) ∈ L' a := by
          constructor
          · intro hwM'
            obtain ⟨y', hy'L', e0, hw_e0⟩ := (mem_sup_zspan_iff (L' a) t' w).mp hwM'
            let e : ℤ := e0 % (s : ℤ)
            have he_nn : 0 ≤ e := Int.emod_nonneg e0 (Int.natCast_ne_zero.mpr hs_pos.ne')
            have he_lt : e < (s : ℤ) := Int.emod_lt_of_pos e0 (Nat.cast_pos.mpr hs_pos)
            let y1 : Fin m → ℝ := y' - (e0 / (s : ℤ)) • ((s : ℤ) • t')
            have hy1L' : y1 ∈ L' a := (L' a).sub_mem hy'L' ((L' a).smul_mem _ (hst'_mem a))
            have hw_e : w = y1 - e • t' := by
              have hdiv := Int.mul_ediv_add_emod e0 (s : ℤ)
              rw [hw_e0]
              dsimp only [y1, e]
              rw [← mul_smul, sub_sub, ← add_smul]
              congr 2; linarith
            have hdiff_eq : B *ᵥ (fun j ↦ ((x - k • z) j : ℝ)) - y1 = (k - e) • t' := by
              rw [sub_smul]
              have : B *ᵥ (fun j ↦ ((x - k • z) j : ℝ)) - k • t' = y1 - e • t' :=
                hw_shift.symm.trans hw_e
              exact eq_sub_of_add_eq (by linear_combination this)
            have hBzL : B *ᵥ (fun j ↦ (z j : ℝ)) ∈ L :=
              (mem_colLatticeSubmodule_iff B _).mpr ⟨z, rfl⟩
            have hke_t : (k - e) • t ∈ L := by
              have h1 : (k - e) • t' ∈ L := by
                rw [← hdiff_eq]
                exact L.sub_mem ((mem_colLatticeSubmodule_iff B _).mpr ⟨_, rfl⟩)
                  (sparsifiedSublattice_le_colLattice B a hy1L')
              have h2 : (k - e) • t = (k - e) • t' + (k - e) • (B *ᵥ (fun j ↦ (z j : ℝ))) := by
                change (k - e) • t = (k - e) • (t - B *ᵥ fun j ↦ (z j : ℝ)) +
                  (k - e) • (B *ᵥ fun j ↦ (z j : ℝ))
                rw [smul_sub]; abel
              rw [h2]
              exact L.add_mem h1 (L.smul_mem _ hBzL)
            have hke0 : k = e := by
              obtain ⟨c, hc⟩ := hord_eq (k - e) hke_t
              have hc0 : c = 0 := by nlinarith
              rw [hc0, mul_zero] at hc
              linarith
            have hsub0 : B *ᵥ (fun j ↦ ((x - k • z) j : ℝ)) - y1 = 0 := by
              rw [hdiff_eq, hke0, sub_self, zero_smul]
            rwa [sub_eq_zero.mp hsub0]
          · intro hmem
            rw [mem_sup_zspan_iff]
            exact ⟨_, hmem, k, hw_shift⟩
        rw [hstep1, mulVec_mem_sparsifiedSublattice_iff hB]
        have hs_ne0 : (s : ZMod q) ≠ 0 := by
          intro h0
          exact hndvd ((ZMod.natCast_eq_zero_iff s q).mp h0)
        have hvec_eq : (fun j ↦ (((s : ℤ) • x - k • d) j : ZMod q)) =
            (s : ZMod q) • (fun j ↦ ((x - k • z) j : ZMod q)) := by
          funext j
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, z, Int.cast_sub, Int.cast_mul,
            Int.cast_natCast]
          have hmul : (s : ZMod q) * (sStar : ZMod q) = 1 := by simpa using hsStar
          calc (s : ZMod q) * (x j : ZMod q) - (k : ZMod q) * (d j : ZMod q)
              = (s : ZMod q) * (x j : ZMod q) -
                  ((s : ZMod q) * (sStar : ZMod q)) * ((k : ZMod q) * (d j : ZMod q)) := by
                  rw [hmul, one_mul]
            _ = (s : ZMod q) *
                  ((x j : ZMod q) - (k : ZMod q) * ((sStar : ZMod q) * (d j : ZMod q))) :=
                  by ring
        rw [hvec_eq, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hs_ne0]
      let hv : Fin n → ZMod q := fun j ↦ (((s : ℤ) • x - k • d) j : ZMod q)
      have hv_ne0 : hv ≠ 0 := by
        intro hv0
        obtain ⟨u0, hu0M, hBu0⟩ := mem_zsmul_of_mem_colLattice_mod_q hLM hv0
        have hsw : (s : ℤ) • w = B *ᵥ (fun j ↦ (((s : ℤ) • x - k • d) j : ℝ)) := by
          have hsub : B *ᵥ (fun j ↦ (((s : ℤ) • x - k • d) j : ℝ)) =
              (s : ℝ) • (B *ᵥ (fun j ↦ (x j : ℝ))) - (k : ℝ) • (B *ᵥ (fun j ↦ (d j : ℝ))) := by
            rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
            congr 1; funext j; simp
          rw [hsub, hx_eq, hd, hw_eq, smul_sub, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast,
            Int.cast_smul_eq_zsmul ℝ, smul_comm (s : ℤ) k t]
        have hwM : w ∈ M := (annoyingSet_eq_openBall_sup p L t r ▸ hwA2.1).1
        obtain ⟨u, huM, hwu⟩ := zsmul_mem_of_coprime hcop hwM ⟨u0, hu0M, hsw.trans hBu0⟩
        have hu0 : u ≠ 0 := fun h ↦ hw0 (by rw [hwu, h, smul_zero])
        have hqnorm : lpNorm p ((q : ℝ) • u) ≤ r := by
          rw [← Int.cast_natCast (R := ℝ) q, Int.cast_smul_eq_zsmul ℝ, ← hwu]
          exact hwnorm.le
        have h2q := two_mul_sub_one_le_openBallCount_of_mem_smul hp hM_lat hqpos huM hu0 hqnorm
        rw [← hA_eq_M] at h2q
        omega
      have hset_eq : {a : Fin n → ZMod q | w ∈ L' a ⊔ Submodule.span ℤ {t'}} =
          {a : Fin n → ZMod q | dotProduct hv a = 0} := by
        ext a; exact hmem_iff a
      rw [hset_eq, uniformZModMeasure_real_apply]
      have hn1 : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        exact hv_ne0 (Subsingleton.elim _ _)
      have hcard : ({a : Fin n → ZMod q | dotProduct hv a = 0}).ncard = q ^ (n - 1) := by
        have h1 := card_ortho_mul_eq (v := hv) hv_ne0
        have h2 : ({a : Fin n → ZMod q | dotProduct hv a = 0}).ncard =
            (Finset.univ.filter fun a : Fin n → ZMod q ↦ dotProduct hv a = 0).card := by
          rw [Set.ncard_eq_toFinset_card']; congr 1; ext a; simp
        rw [h2]
        have hqn : q ^ n = q * q ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
        rw [hqn, mul_comm q] at h1
        exact Nat.eq_of_mul_eq_mul_right hqpos h1
      rw [hcard]
      have hqn : (q : ℝ) ^ n = (q : ℝ) * (q : ℝ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
      rw [hqn, Nat.cast_pow]
      have hpow_ne : (q : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hqposR.ne'
      field_simp [hqposR.ne', hpow_ne]
    have hle_sum :
        μ.real {a | minDist p (L' a ⊔ Submodule.span ℤ {t'}) < r} ≤
          ∑ w ∈ hA2_fin.toFinset, μ.real {a | w ∈ L' a ⊔ Submodule.span ℤ {t'}} :=
      (measureReal_mono hsub_union (measure_ne_top μ _)).trans
        (measureReal_biUnion_finset_le _ _)
    have hsum_eq :
        ∑ w ∈ hA2_fin.toFinset, μ.real {a | w ∈ L' a ⊔ Submodule.span ℤ {t'}} =
          ((A : ℝ) - 1) / (q : ℝ) := by
      rw [Finset.sum_congr rfl hprob_w, Finset.sum_const, nsmul_eq_mul]
      have hcard_eq : (hA2_fin.toFinset.card : ℝ) = (A : ℝ) - 1 := by
        have h1 : hA2_fin.toFinset.card = A2.ncard := (Set.ncard_eq_toFinset_card A2 hA2_fin).symm
        have h2 : (A2.ncard : ℝ) + 1 = (A : ℝ) := by exact_mod_cast hA2_card
        rw [h1]; linarith
      rw [hcard_eq, mul_one_div]
    exact hle_sum.trans_eq hsum_eq
  have hPart2 : ∀ δ : ℝ, 0 < δ → 0 < G →
      μ.real {a | (closedBallCount p ((fun v ↦ v - t') '' (L' a : Set (Fin m → ℝ))) r : ℝ) ≤
        (1 - δ) * (G : ℝ) / (q : ℝ)} <
        ((if s = 2 then (2 : ℝ) else 1) * (q : ℝ)) / (δ ^ 2 * (G : ℝ)) := by
    intro δ hδ hGpos
    have hGfin : (goodSet p L t r).Finite := finite_goodSet hp hL_rank.isLattice t r
    have hGcard : hGfin.toFinset.card = G := (Set.ncard_eq_toFinset_card _ hGfin).symm
    let eG : Fin G ≃ hGfin.toFinset :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hGcard])).symm
    let v : Fin G → (Fin m → ℝ) := fun i ↦ (eG i).1
    have hv_good : ∀ i : Fin G, v i ∈ L ∧ lpNorm p (v i - t) = r := fun i ↦
      hGfin.mem_toFinset.mp (eG i).2
    have hv_inj : Function.Injective v := fun i₁ i₂ h ↦ eG.injective (Subtype.ext h)
    let x : Fin G → (Fin n → ℤ) := fun i ↦
      ((mem_colLatticeSubmodule_iff B (v i)).mp (hv_good i).1).choose
    have hx_eq : ∀ i : Fin G, B *ᵥ (fun j ↦ (x i j : ℝ)) = v i := fun i ↦
      ((mem_colLatticeSubmodule_iff B (v i)).mp (hv_good i).1).choose_spec
    let h : Fin G → (Fin n → ZMod q) := fun i j ↦ (((s : ℤ) • x i - d) j : ZMod q)
    have hBz_mem_iff : ∀ (i : Fin G) (a : Fin n → ZMod q),
        v i - B *ᵥ (fun j ↦ (z j : ℝ)) ∈ L' a ↔ dotProduct (h i) a = 0 := fun i a ↦ by
      have heq : v i - B *ᵥ (fun j ↦ (z j : ℝ)) = B *ᵥ (fun j ↦ ((x i - z) j : ℝ)) := by
        rw [← hx_eq i, ← Matrix.mulVec_sub]
        congr 1; funext j; simp
      rw [heq, mulVec_mem_sparsifiedSublattice_iff hB]
      have hs_ne0 : (s : ZMod q) ≠ 0 := fun h0 ↦
        hndvd ((ZMod.natCast_eq_zero_iff s q).mp h0)
      have hvec_eq : h i = (s : ZMod q) • (fun j ↦ ((x i - z) j : ZMod q)) := by
        funext j
        simp only [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, z, Int.cast_sub, Int.cast_mul,
          Int.cast_natCast]
        have hmul : (s : ZMod q) * (sStar : ZMod q) = 1 := by simpa using hsStar
        calc (s : ZMod q) * (x i j : ZMod q) - (d j : ZMod q)
            = (s : ZMod q) * (x i j : ZMod q) -
                ((s : ZMod q) * (sStar : ZMod q)) * (d j : ZMod q) := by rw [hmul, one_mul]
          _ = (s : ZMod q) * ((x i j : ZMod q) - (sStar : ZMod q) * (d j : ZMod q)) := by ring
      rw [hvec_eq, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hs_ne0]
    have hortho_le : ∀ a : Fin n → ZMod q,
        orthoCount h a ≤ closedBallCount p ((fun w ↦ w - t') '' (L' a : Set (Fin m → ℝ))) r := by
      intro a
      rw [orthoCount_def, closedBallCount_def]
      have hfin_img :
          ({w ∈ (fun u ↦ u - t') '' (L' a : Set (Fin m → ℝ)) | lpNorm p w ≤ r}).Finite := by
        have hfin_pre : ({u ∈ (L' a : Set (Fin m → ℝ)) | lpNorm p (u - t') ≤ r}).Finite :=
          finite_inter_lpBall hp (hPart0 a).1.isLattice t' r
        refine (hfin_pre.image (fun u ↦ u - t')).subset ?_
        rintro w ⟨⟨u, huL', rfl⟩, hle⟩
        exact ⟨u, ⟨huL', hle⟩, rfl⟩
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun i : Fin G ↦ (v i - B *ᵥ (fun j ↦ (z j : ℝ))) - t')
        ?_ ?_ hfin_img
      · intro i hi
        have hdot : dotProduct (h i) a = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
        have hmem : v i - B *ᵥ (fun j ↦ (z j : ℝ)) ∈ L' a := (hBz_mem_iff i a).mpr hdot
        refine ⟨⟨v i - B *ᵥ (fun j ↦ (z j : ℝ)), hmem, rfl⟩, ?_⟩
        have hdiff : (v i - B *ᵥ (fun j ↦ (z j : ℝ))) - t' = v i - t := by
          change (v i - B *ᵥ (fun j ↦ (z j : ℝ))) - (t - B *ᵥ (fun j ↦ (z j : ℝ))) = v i - t
          abel
        rw [hdiff, (hv_good i).2]
      · intro i₁ _ i₂ _ heq
        dsimp only at heq
        have hd1 : (v i₁ - B *ᵥ (fun j ↦ (z j : ℝ))) - t' = v i₁ - t := by
          change (v i₁ - B *ᵥ (fun j ↦ (z j : ℝ))) - (t - B *ᵥ (fun j ↦ (z j : ℝ))) = v i₁ - t
          abel
        have hd2 : (v i₂ - B *ᵥ (fun j ↦ (z j : ℝ))) - t' = v i₂ - t := by
          change (v i₂ - B *ᵥ (fun j ↦ (z j : ℝ))) - (t - B *ᵥ (fun j ↦ (z j : ℝ))) = v i₂ - t
          abel
        rw [hd1, hd2] at heq
        exact hv_inj (sub_left_inj.mp heq)
    have hsub_ev :
        {a : Fin n → ZMod q |
          (closedBallCount p ((fun w ↦ w - t') '' (L' a : Set (Fin m → ℝ))) r : ℝ) ≤
            (1 - δ) * (G : ℝ) / (q : ℝ)} ⊆
        {a : Fin n → ZMod q | (orthoCount h a : ℝ) ≤ (1 - δ) * (G : ℝ) / (q : ℝ)} := by
      intro a ha
      have hle : (orthoCount h a : ℝ) ≤
          (closedBallCount p ((fun w ↦ w - t') '' (L' a : Set (Fin m → ℝ))) r : ℝ) :=
        Nat.cast_le.mpr (hortho_le a)
      exact hle.trans ha
    have hh_ne0 : ∀ i : Fin G, h i ≠ 0 := by
      intro i hi0
      obtain ⟨u0, hu0M, hBu0⟩ := mem_zsmul_of_mem_colLattice_mod_q hLM hi0
      have hsu : (s : ℤ) • (v i - t) = B *ᵥ (fun j ↦ (((s : ℤ) • x i - d) j : ℝ)) := by
        have hsub : B *ᵥ (fun j ↦ (((s : ℤ) • x i - d) j : ℝ)) =
            (s : ℝ) • (B *ᵥ (fun j ↦ (x i j : ℝ))) - B *ᵥ (fun j ↦ (d j : ℝ)) := by
          rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
          congr 1; funext j; simp
        rw [hsub, hx_eq i, hd, smul_sub, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
      have huiM : v i - t ∈ M := M.sub_mem (hLM (hv_good i).1) htM
      obtain ⟨u, huM, hu_eq⟩ := zsmul_mem_of_coprime hcop huiM ⟨u0, hu0M, hsu.trans hBu0⟩
      have hu0 : u ≠ 0 := by
        intro h0
        have hnorm0 : lpNorm p (v i - t) = 0 := by
          rw [hu_eq, h0, smul_zero, lpNorm_zero hp0]
        linarith [(hv_good i).2]
      have hqnorm : lpNorm p ((q : ℝ) • u) ≤ r := by
        rw [← Int.cast_natCast (R := ℝ) q, Int.cast_smul_eq_zsmul ℝ, ← hu_eq, (hv_good i).2]
      have h2q := two_mul_sub_one_le_openBallCount_of_mem_smul hp hM_lat hqpos huM hu0 hqnorm
      rw [← hA_eq_M] at h2q
      omega
    have hdep_imp : ∀ i j : Fin G, i ≠ j → ∀ c : ZMod q, h i = c • h j →
        v i - t = -(v j - t) := by
      intro i j hij c hc
      let k : ℤ := c.val
      have hk_cast : (k : ZMod q) = c := by simp [k]
      have hvec0 :
          (fun l ↦ ((((s : ℤ) • x i - d) - k • ((s : ℤ) • x j - d)) l : ZMod q)) = 0 := by
        funext l
        have hl := congr_fun hc l
        simp only [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
          hk_cast] at hl ⊢
        exact sub_eq_zero.mpr hl
      obtain ⟨u0, hu0M, hBu0⟩ := mem_zsmul_of_mem_colLattice_mod_q hLM hvec0
      have hsu : (s : ℤ) • ((v i - t) - k • (v j - t)) =
          B *ᵥ (fun l ↦ ((((s : ℤ) • x i - d) - k • ((s : ℤ) • x j - d)) l : ℝ)) := by
        have h1 : B *ᵥ (fun l ↦ (((s : ℤ) • x i - d) l : ℝ)) = (s : ℤ) • (v i - t) := by
          have hsub : B *ᵥ (fun l ↦ (((s : ℤ) • x i - d) l : ℝ)) =
              (s : ℝ) • (B *ᵥ (fun l ↦ (x i l : ℝ))) - B *ᵥ (fun l ↦ (d l : ℝ)) := by
            rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]; congr 1; funext l; simp
          rw [hsub, hx_eq i, hd, ← Int.cast_smul_eq_zsmul ℝ (s : ℤ) t, Int.cast_natCast,
            ← smul_sub, ← Int.cast_smul_eq_zsmul ℝ (s : ℤ) (v i - t), Int.cast_natCast]
        have h2 : B *ᵥ (fun l ↦ (((s : ℤ) • x j - d) l : ℝ)) = (s : ℤ) • (v j - t) := by
          have hsub : B *ᵥ (fun l ↦ (((s : ℤ) • x j - d) l : ℝ)) =
              (s : ℝ) • (B *ᵥ (fun l ↦ (x j l : ℝ))) - B *ᵥ (fun l ↦ (d l : ℝ)) := by
            rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]; congr 1; funext l; simp
          rw [hsub, hx_eq j, hd, ← Int.cast_smul_eq_zsmul ℝ (s : ℤ) t, Int.cast_natCast,
            ← smul_sub, ← Int.cast_smul_eq_zsmul ℝ (s : ℤ) (v j - t), Int.cast_natCast]
        have h3 : B *ᵥ (fun l ↦ ((((s : ℤ) • x i - d) - k • ((s : ℤ) • x j - d)) l : ℝ)) =
            B *ᵥ (fun l ↦ (((s : ℤ) • x i - d) l : ℝ)) -
              (k : ℝ) • (B *ᵥ (fun l ↦ (((s : ℤ) • x j - d) l : ℝ))) := by
          rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]; congr 1; funext l; simp
        rw [h3, h1, h2, smul_sub, Int.cast_smul_eq_zsmul ℝ, smul_comm (s : ℤ) k]
      have hdiffM : (v i - t) - k • (v j - t) ∈ M :=
        M.sub_mem (M.sub_mem (hLM (hv_good i).1) htM)
          (M.smul_mem k (M.sub_mem (hLM (hv_good j).1) htM))
      obtain ⟨w, hwM, hw_eq⟩ := zsmul_mem_of_coprime hcop hdiffM ⟨u0, hu0M, hsu.trans hBu0⟩
      have hdep_M : ∃ k' : ℤ, ∃ w' ∈ M, v i - t = k' • (v j - t) + (q : ℤ) • w' :=
        ⟨k, w, hwM, eq_add_of_sub_eq' hw_eq⟩
      have hne_pos : v i - t ≠ v j - t := fun heq ↦ hij (hv_inj (sub_left_inj.mp heq))
      by_contra hne_neg
      have hqle := le_openBallCount_of_sub_smul_mem_smul hp hM_lat hr
        (M.sub_mem (hLM (hv_good j).1) htM)
        (hv_good i).2 (hv_good j).2 hne_pos hne_neg hq3 hqOdd hdep_M
      rw [← hA_eq_M] at hqle
      omega
    by_cases hs2 : s = 2
    · simp only [hs2, ↓reduceIte]
      have h2tL : (2 : ℤ) • t ∈ L := by simpa only [hs2, Nat.cast_ofNat] using hstL
      have hex_pair : ∀ i : Fin G, ∃ j : Fin G, v j = (2 : ℤ) • t - v i := fun i ↦ by
        have hmem : (2 : ℤ) • t - v i ∈ goodSet p L t r := by
          refine ⟨L.sub_mem h2tL (hv_good i).1, ?_⟩
          have heq : ((2 : ℤ) • t - v i) - t = -(v i - t) := by
            rw [two_smul]; abel
          rw [heq, lpNorm_neg, (hv_good i).2]
        refine ⟨eG.symm ⟨(2 : ℤ) • t - v i, hGfin.mem_toFinset.mpr hmem⟩, ?_⟩
        simp [v]
      let σ : Fin G → Fin G := fun i ↦ (hex_pair i).choose
      have hσ_v : ∀ i : Fin G, v (σ i) = (2 : ℤ) • t - v i := fun i ↦ (hex_pair i).choose_spec
      have hσ_ne : ∀ i : Fin G, σ i ≠ i := fun i heq ↦ by
        have h1 := hσ_v i
        rw [heq] at h1
        have hv_eq : v i = t := by
          have h2 : (2 : ℝ) • v i = (2 : ℝ) • t := by
            have h2Z : v i + v i = (2 : ℤ) • t := eq_add_of_sub_eq' h1.symm |>.symm
            rw [← two_smul ℤ] at h2Z
            simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_ofNat] using h2Z
          exact smul_right_injective (Fin m → ℝ) two_ne_zero h2
        exact ht_not (hv_eq ▸ (hv_good i).1)
      have hσ_inv : ∀ i : Fin G, σ (σ i) = i := fun i ↦ by
        apply hv_inj
        rw [hσ_v (σ i), hσ_v i]
        abel
      have hσ_neg : ∀ i : Fin G, h (σ i) = -h i := fun i ↦ by
        have hx_sum : x (σ i) + x i = d := by
          apply mulVec_intCast_injective hB
          dsimp only
          have hadd : B *ᵥ (fun j ↦ ((x (σ i) + x i) j : ℝ)) = v (σ i) + v i := by
            rw [← hx_eq (σ i), ← hx_eq i, ← Matrix.mulVec_add]
            congr 1; funext j; simp
          rw [hadd, hσ_v i, hd, hs2]
          abel
        funext j
        have hxj0 : x (σ i) j + x i j = d j := congr_fun hx_sum j
        have hxj : (x (σ i) j : ZMod q) + (x i j : ZMod q) = (d j : ZMod q) := by
          have h1 := congr_arg (Int.cast : ℤ → ZMod q) hxj0
          simpa only [Int.cast_add] using h1
        simp only [h, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hs2,
          Int.cast_sub, Int.cast_mul]
        linear_combination 2 * hxj
      have hind_pair : ∀ i j, j ≠ i → j ≠ σ i → ∀ c : ZMod q, h i ≠ c • h j := by
        intro i j hji hjσ c hc
        have hneg := hdep_imp i j hji.symm c hc
        have hv_eq : v j = (2 : ℤ) • t - v i := by
          rw [two_smul]
          funext l
          have hl := congr_fun hneg l
          simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hl ⊢
          linarith
        exact hjσ (hv_inj (hv_eq.trans (hσ_v i).symm))
      exact (measureReal_mono hsub_ev (measure_ne_top μ _)).trans_lt
        (chebyshev_concentration_paired h hGpos hh_ne0 σ hσ_ne hσ_inv hσ_neg hind_pair hδ)
    · simp only [hs2, ↓reduceIte, one_mul]
      have hind : ∀ i j : Fin G, i ≠ j → ∀ c : ZMod q, h i ≠ c • h j := by
        intro i j hij c hc
        have hneg := hdep_imp i j hij c hc
        have h2tL : (2 : ℤ) • t ∈ L := by
          have heq : (2 : ℤ) • t = v i + v j := by
            rw [two_smul]
            exact eq_add_of_sub_eq (by linear_combination -hneg)
          rw [heq]
          exact L.add_mem (hv_good i).1 (hv_good j).1
        have hle2 := hs_min 2 (by norm_num) h2tL
        omega
      exact (measureReal_mono hsub_ev (measure_ne_top μ _)).trans_lt
        (chebyshev_concentration_lt h hGpos hh_ne0 hind hδ)
  exact ⟨hPart0, hPart1, hPart2⟩

end SparsificationProp

end Papers.arxiv_2610_14380

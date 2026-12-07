module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh Viet Khanh, Vo Hoang Thanh, "Matrix
   generators for the unit groups of $L_K(1,d)$", arXiv:2607.10351v1,
   https://arxiv.org/abs/2607.10351v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10351.Defs

/-!
# Leaf Sets and Matrix Units in $L_K(1, d)$

This module formalizes Section 2 and the $d$-ary leaf-set foundations of Section 7 of
Huynh Viet Khanh and Vo Hoang Thanh, *Matrix generators for the unit groups of $L_K(1,d)$*
(`arXiv:2607.10351v1`).

## Main declarations

* `Papers.arxiv_2607_10351.realWord_mul_ghostWord_eq_sum_layer`: refinement identity
  $\mu \nu^* = \sum_{|\delta| = r} \mu \delta (\nu \delta)^*$ (`lem:refinement-identity`).
* `Papers.arxiv_2607_10351.linearIndependent_realWord`: $K$-linear independence of real path
  monomials in $L_K(1, d)$ for $2 \le d$.
* `Papers.arxiv_2607_10351.exists_isLeafSet_superset_of_antichain`: extension of any finite prefix
  antichain to a $d$-ary leaf set (`lem:extend-antichain`).
* `Papers.arxiv_2607_10351.isLeafSet_iff_cuntzKrieger`,
  `Papers.arxiv_2607_10351.OrderedLeafSet.cuntzKrieger_iff_orderedLeafSet`: equivalence between
  $d$-ary leaf sets (and ordered leaf sets) and the Cuntz--Krieger matrix-unit relations
  (`lem:leaf-set-relations`).
* `Papers.arxiv_2607_10351.thetaAlgEquiv`, `Papers.arxiv_2607_10351.thetaUnitsEquiv`: the
  unital $K$-algebra isomorphism $\Theta_C : M_n(L_d) \simeq_K L_d$ and induced group isomorphism
  $\GL_n(L_d) \simeq L_d^\times$ (`prop:theta-isomorphism`).
* `Papers.arxiv_2607_10351.witness_leafSets_and_theta`: non-vacuity witness instantiating
  ordered leaf sets, antichain extension, and $\Theta_C$.

## Source correspondence

* `lem:leaf-set-relations`, `lem:extend-antichain`, `lem:refinement-identity`,
  `prop:theta-isomorphism`, and Section 7 (`sec:higher-arity`) of `arXiv:2607.10351v1`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open TauCeti TauCeti.LeavittPathAlgebra

namespace Papers.arxiv_2607_10351

/-! ### Prefix incomparability and real/ghost monomial algebra -/

theorem PrefixIncomparable.symm {d : ℕ} {u v : Word d} (h : PrefixIncomparable u v) :
    PrefixIncomparable v u :=
  prefixIncomparable_iff.mpr ⟨(prefixIncomparable_iff.mp h).2, (prefixIncomparable_iff.mp h).1⟩

theorem PrefixIncomparable.ne {d : ℕ} {u v : Word d} (h : PrefixIncomparable u v) : u ≠ v := by
  rintro rfl
  exact (prefixIncomparable_iff.mp h).1 List.prefix_rfl

theorem prefixIncomparable_append_left {d : ℕ} {u v : Word d} (h : PrefixIncomparable u v)
    (w₁ w₂ : Word d) : PrefixIncomparable (u ++ w₁) (v ++ w₂) := by
  have hnot : ∀ {a b x y : Word d}, ¬ (a <+: b) → ¬ (b <+: a) → ¬ (a ++ x <+: b ++ y) := by
    rintro a b x y hab hba ⟨t, ht⟩
    rcases List.append_eq_append_iff.mp (by simpa [List.append_assoc] using ht) with
      ⟨s, rfl, _⟩ | ⟨s, rfl, _⟩
    · exact hab ⟨s, rfl⟩
    · exact hba ⟨s, rfl⟩
  rw [prefixIncomparable_iff] at h ⊢
  exact ⟨hnot h.1 h.2, hnot h.2 h.1⟩

@[simp]
theorem realWord_nil (R : Type*) [CommRing R] (d : ℕ) : realWord R d [] = 1 := by
  simp [realWord_def]

@[simp]
theorem ghostWord_nil (R : Type*) [CommRing R] (d : ℕ) : ghostWord R d [] = 1 := by
  simp [ghostWord_def]

@[simp]
theorem realWord_singleton (R : Type*) [CommRing R] (d : ℕ) (i : Fin d) :
    realWord R d [i] = ghostArrow R (RoseQuiver.petal i) := by
  simp [realWord_def]

@[simp]
theorem ghostWord_singleton (R : Type*) [CommRing R] (d : ℕ) (i : Fin d) :
    ghostWord R d [i] = realArrow R (RoseQuiver.petal i) := by
  simp [ghostWord_def]

@[simp]
theorem realWord_append (R : Type*) [CommRing R] (d : ℕ) (u v : Word d) :
    realWord R d (u ++ v) = realWord R d u * realWord R d v := by
  simp [realWord_def]

@[simp]
theorem ghostWord_append (R : Type*) [CommRing R] (d : ℕ) (u v : Word d) :
    ghostWord R d (u ++ v) = ghostWord R d v * ghostWord R d u := by
  simp [ghostWord_def]

/-- Fundamental Cuntz--Krieger inner product $\alpha^* \alpha = 1$ for every word $\alpha$. -/
@[simp]
theorem ghostWord_mul_realWord_self (R : Type*) [CommRing R] (d : ℕ) (u : Word d) :
    ghostWord R d u * realWord R d u = 1 := by
  induction u with
  | nil => simp
  | cons i u ih =>
    have hcons : i :: u = [i] ++ u := rfl
    rw [hcons, ghostWord_append, realWord_append, ← mul_assoc,
      mul_assoc (ghostWord R d u), ghostWord_singleton, realWord_singleton,
      rose_realArrow_mul_ghostArrow_self]
    simp [ih]

/-- Evaluation of $\alpha^* \beta$ in $L_R(1, d)$ (Section 2). -/
theorem ghostWord_mul_realWord (R : Type*) [CommRing R] (d : ℕ) (u v : Word d) :
    ghostWord R d u * realWord R d v =
      if u <+: v then realWord R d (v.drop u.length)
      else if v <+: u then ghostWord R d (u.drop v.length)
      else 0 := by
  induction u generalizing v with
  | nil => simp
  | cons i u ih =>
    cases v with
    | nil => simp
    | cons j v =>
      have hi : i :: u = [i] ++ u := rfl
      have hj : j :: v = [j] ++ v := rfl
      rw [hi, hj, ghostWord_append, realWord_append, ← mul_assoc,
        mul_assoc (ghostWord R d u), ghostWord_singleton, realWord_singleton,
        rose_realArrow_mul_ghostArrow]
      by_cases hij : i = j
      · subst hij; simp [ih v]
      · simp [hij, Ne.symm hij]

theorem ghostWord_mul_realWord_of_incomparable {R : Type*} [CommRing R] {d : ℕ}
    {u v : Word d} (h : PrefixIncomparable u v) :
    ghostWord R d u * realWord R d v = 0 := by
  rw [ghostWord_mul_realWord]
  rw [prefixIncomparable_iff] at h
  simp [h.1, h.2]

theorem ghostWord_mul_realWord_of_prefix_left {R : Type*} [CommRing R] {d : ℕ}
    {u w : Word d} :
    ghostWord R d u * realWord R d (u ++ w) = realWord R d w := by
  rw [realWord_append, ← mul_assoc, ghostWord_mul_realWord_self, one_mul]

theorem ghostWord_mul_realWord_of_prefix_right {R : Type*} [CommRing R] {d : ℕ}
    {u w : Word d} :
    ghostWord R d (u ++ w) * realWord R d u = ghostWord R d w := by
  rw [ghostWord_append, mul_assoc, ghostWord_mul_realWord_self, mul_one]

/-- Refinement identity (`lem:refinement-identity`): for $\mu, \nu \in \{0, \dots, d-1\}^*$ and
$r \ge 0$, $\mu \nu^* = \sum_{|\delta| = r} \mu \delta (\nu \delta)^*$. -/
theorem realWord_mul_ghostWord_eq_sum_layer (R : Type*) [CommRing R] {d : ℕ} [NeZero d]
    (u v : Word d) (r : ℕ) :
    realWord R d u * ghostWord R d v =
      ∑ w : Fin r → Fin d,
        realWord R d (u ++ List.ofFn w) * ghostWord R d (v ++ List.ofFn w) := by
  have hlayer : ∀ m : ℕ,
      (∑ w : Fin m → Fin d,
        realWord R d (List.ofFn w) * ghostWord R d (List.ofFn w)) = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← (Fin.consEquiv fun _ : Fin (m + 1) ↦ Fin d).sum_comp, Fintype.sum_prod_type]
      change (∑ i : Fin d, ∑ w : Fin m → Fin d,
        realWord R d (List.ofFn (Fin.cons i w)) * ghostWord R d (List.ofFn (Fin.cons i w))) = 1
      have hstep : ∀ (i : Fin d) (w : Fin m → Fin d),
          realWord R d (List.ofFn (Fin.cons i w)) * ghostWord R d (List.ofFn (Fin.cons i w)) =
            ghostArrow R (RoseQuiver.petal i) *
              (realWord R d (List.ofFn w) * ghostWord R d (List.ofFn w)) *
              realArrow R (RoseQuiver.petal i) := by
        intro i w
        have hcons : List.ofFn (Fin.cons i w) = [i] ++ List.ofFn w := by simp [List.ofFn_succ]
        rw [hcons, realWord_append, ghostWord_append, realWord_singleton, ghostWord_singleton,
          mul_assoc, mul_assoc, ← mul_assoc (realWord R d (List.ofFn w))]
      simp_rw [hstep, ← Finset.sum_mul, ← Finset.mul_sum]
      simp [ih, sum_rose_ghostArrow_mul_realArrow]
  calc
    realWord R d u * ghostWord R d v
        = realWord R d u * 1 * ghostWord R d v := by simp
    _ = realWord R d u *
          (∑ w : Fin r → Fin d,
            realWord R d (List.ofFn w) * ghostWord R d (List.ofFn w)) *
          ghostWord R d v := by rw [hlayer r]
    _ = ∑ w : Fin r → Fin d,
          realWord R d (u ++ List.ofFn w) * ghostWord R d (v ++ List.ofFn w) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [realWord_append, ghostWord_append, mul_assoc, mul_assoc, mul_assoc]

/-! ### Linear independence of real path monomials -/

private def encodeWord (d : ℕ) : Word d → ℕ
  | [] => 1
  | i :: u => d * encodeWord d u + i.val

private theorem encodeWord_pos {d : ℕ} (hd : 2 ≤ d) (u : Word d) : 1 ≤ encodeWord d u := by
  induction u with
  | nil => simp [encodeWord]
  | cons i u ih =>
    simp only [encodeWord]
    have hmul : 1 ≤ d * encodeWord d u := Nat.mul_pos (by omega) ih
    omega

private theorem encodeWord_injective {d : ℕ} (hd : 2 ≤ d) : Function.Injective (encodeWord d) := by
  intro u
  induction u with
  | nil =>
    intro v hv; cases v with
    | nil => rfl
    | cons j v =>
      have := Nat.mul_le_mul hd (encodeWord_pos hd v); simp only [encodeWord] at hv; omega
  | cons i u ih =>
    intro v hv; cases v with
    | nil =>
      have := Nat.mul_le_mul hd (encodeWord_pos hd u); simp only [encodeWord] at hv; omega
    | cons j v =>
      simp only [encodeWord] at hv
      have hij : i = j := Fin.ext <| by
        simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using
          congrArg (· % d) hv
      subst hij
      rw [ih <| by
        simpa [Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt i.isLt] using
          congrArg (· / d) hv]

private theorem roseFinsuppRep_realWord_single_one (K : Type*) [CommRing K] {d : ℕ} [NeZero d]
    (u : Word d) :
    roseFinsuppRep K d (realWord K d u) (Finsupp.single 1 (1 : K)) =
      Finsupp.single (encodeWord d u) 1 := by
  induction u with
  | nil => simp [encodeWord]
  | cons i u ih =>
    have hcons : i :: u = [i] ++ u := rfl
    rw [hcons, realWord_append, map_mul, mul_apply_eq_comp, ih, realWord_singleton,
      roseFinsuppRep_ghostArrow, roseShiftOp_single]
    simp [encodeWord]

/-- Over any commutative ring `K` and for `2 ≤ d`, the real path monomials `realWord K d u`
($u \in \{0, \dots, d-1\}^*$) are $K$-linearly independent in $L_K(1, d)$. -/
theorem linearIndependent_realWord (K : Type*) [CommRing K] {d : ℕ} (hd : 2 ≤ d) :
    LinearIndependent K (realWord K d) := by
  have _ : NeZero d := ⟨by omega⟩
  rw [linearIndependent_iff']
  intro s c hc u hu
  have happ := congrArg (fun x ↦ roseFinsuppRep K d x (Finsupp.single 1 (1 : K))) hc
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    roseFinsuppRep_realWord_single_one, map_zero, LinearMap.zero_apply] at happ
  have hcoeff := congrArg (Finsupp.lapply (encodeWord d u) : (ℕ →₀ K) →ₗ[K] K) happ
  simp only [map_sum, map_smul, Finsupp.lapply_apply, map_zero] at hcoeff
  rw [Finset.sum_eq_single u] at hcoeff
  · simp only [Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoeff
    exact hcoeff
  · intro v _ hvu
    have hne : encodeWord d u ≠ encodeWord d v := fun h ↦ hvu (encodeWord_injective hd h).symm
    simp [hne]
  · intro hu_not
    exact absurd hu hu_not

/-! ### Leaf sets, cylinder partitions, and Cuntz--Krieger relations -/

theorem cylinder_subset_cylinder_of_prefix {d : ℕ} {u v : Word d} (h : u <+: v) :
    cylinder v ⊆ cylinder u :=
  List.IsPrefix.wordCylinder_subset h

theorem disjoint_cylinder_of_incomparable {d : ℕ} {u v : Word d} (h : PrefixIncomparable u v) :
    Disjoint (cylinder u) (cylinder v) := by
  rw [Set.disjoint_left]
  intro ξ hξu hξv
  rw [prefixIncomparable_iff] at h
  rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hξu hξv with huv | hvu
  · exact h.1 huv
  · exact h.2 hvu

theorem prefixIncomparable_of_disjoint_cylinder {d : ℕ} [NeZero d] {u v : Word d}
    (hdisj : Disjoint (cylinder u) (cylinder v)) : PrefixIncomparable u v := by
  let _ : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  rw [prefixIncomparable_iff, ← not_or]
  exact PiNat.disjoint_wordCylinder_iff.mp hdisj

/-- Any two distinct words in a $d$-ary leaf set are prefix-incomparable. -/
theorem IsLeafSet.prefixIncomparable {d : ℕ} [NeZero d] {C : Finset (Word d)} (hC : IsLeafSet d C)
    {u v : Word d} (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) : PrefixIncomparable u v := by
  refine prefixIncomparable_of_disjoint_cylinder (Set.disjoint_left.mpr fun ξ hξu hξv ↦ hne ?_)
  exact ((isLeafSet_iff.mp hC) ξ).unique ⟨hu, hξu⟩ ⟨hv, hξv⟩

/-- The root `{[]}` is a $d$-ary leaf set. -/
theorem isLeafSet_singleton_nil (d : ℕ) : IsLeafSet d {[]} := by
  rw [isLeafSet_iff]
  intro ξ
  refine ⟨[], ⟨Finset.mem_singleton_self [], mem_cylinder_iff.mpr fun k ↦ Fin.elim0 k⟩, ?_⟩
  rintro u ⟨hu, _⟩
  exact Finset.mem_singleton.mp hu

/-- The uniform layer $\{0, \dots, d-1\}^N$ of words of length $N$ is a $d$-ary leaf set. -/
theorem isLeafSet_layer (d N : ℕ) :
    IsLeafSet d (Finset.univ.image fun w : Fin N → Fin d ↦ List.ofFn w) := by
  rw [isLeafSet_iff]
  intro ξ
  let w₀ : Fin N → Fin d := fun k ↦ ξ k.val
  refine ⟨List.ofFn w₀, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ w₀),
    mem_cylinder_iff.mpr fun k ↦ ?_⟩, ?_⟩
  · simp [w₀]
  · rintro u ⟨hu, hξu⟩
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hu
    congr 1
    funext k
    have hk : k.val < (List.ofFn w).length := by simp
    simpa [w₀] using (mem_cylinder_iff.mp hξu ⟨k.val, hk⟩).symm

/-- `lem:extend-antichain` (extended to $d$-ary trees): every finite antichain in the prefix order
on $\{0, \dots, d-1\}^*$ is contained in a $d$-ary leaf set. -/
theorem exists_isLeafSet_superset_of_antichain {d : ℕ} (F : Finset (Word d))
    (hantichain : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → PrefixIncomparable u v) :
    ∃ C : Finset (Word d), F ⊆ C ∧ IsLeafSet d C := by
  by_cases hF : F = ∅
  · subst hF; exact ⟨{[]}, Finset.empty_subset _, isLeafSet_singleton_nil d⟩
  · let N : ℕ := F.sup List.length + 1
    let layer : Finset (Word d) := Finset.univ.image fun w : Fin N → Fin d ↦ List.ofFn w
    let extra : Finset (Word d) := layer.filter fun μ ↦ ∀ u ∈ F, ¬ (u <+: μ)
    refine ⟨F ∪ extra, Finset.subset_union_left, isLeafSet_iff.mpr fun ξ ↦ ?_⟩
    obtain ⟨μ, ⟨hμ_layer, hξμ⟩, hμ_uniq⟩ := isLeafSet_iff.mp (isLeafSet_layer d N) ξ
    have hμ_len : μ.length = N := by
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hμ_layer; simp [N]
    by_cases hex : ∃ u ∈ F, u <+: μ
    · obtain ⟨u₀, hu₀F, hu₀μ⟩ := hex
      refine ⟨u₀, ⟨Finset.mem_union_left _ hu₀F,
        cylinder_subset_cylinder_of_prefix hu₀μ hξμ⟩, ?_⟩
      rintro v ⟨hvC, hξv⟩
      rcases Finset.mem_union.mp hvC with hvF | hv_extra
      · by_contra hne
        exact Set.disjoint_left.mp
          (disjoint_cylinder_of_incomparable (hantichain u₀ hu₀F v hvF (Ne.symm hne)))
          (cylinder_subset_cylinder_of_prefix hu₀μ hξμ) hξv
      · exfalso
        have hv_filt := Finset.mem_filter.mp hv_extra
        exact hv_filt.2 u₀ hu₀F ((hμ_uniq v ⟨hv_filt.1, hξv⟩) ▸ hu₀μ)
    · push Not at hex
      refine ⟨μ, ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hμ_layer, hex⟩), hξμ⟩, ?_⟩
      rintro v ⟨hvC, hξv⟩
      rcases Finset.mem_union.mp hvC with hvF | hv_extra
      · exfalso
        have hv_lt : v.length < N := Nat.lt_succ_of_le (Finset.le_sup hvF)
        apply hex v hvF
        refine List.prefix_iff_getElem.mpr ⟨Nat.le_of_lt (hμ_len.symm ▸ hv_lt), fun i hi ↦ ?_⟩
        have hiN : i < μ.length := hμ_len.symm ▸ Nat.lt_trans hi hv_lt
        rw [← mem_cylinder_iff.mp hξv ⟨i, hi⟩, ← mem_cylinder_iff.mp hξμ ⟨i, hiN⟩]
      · exact hμ_uniq v ⟨(Finset.mem_filter.mp hv_extra).1, hξv⟩

theorem isLeafSet_simpleExpand {d : ℕ} {C : Finset (Word d)} (hC : IsLeafSet d C)
    {γ : Word d} (hγ : γ ∈ C) : IsLeafSet d (simpleExpand C γ) := by
  rw [isLeafSet_iff] at hC ⊢
  intro ξ
  obtain ⟨u, ⟨huC, hξu⟩, hu_uniq⟩ := hC ξ
  by_cases huγ : u = γ
  · subst huγ
    let i₀ : Fin d := ξ u.length
    refine ⟨u ++ [i₀], ⟨?_, mem_cylinder_iff.mpr fun k ↦ ?_⟩, ?_⟩
    · rw [simpleExpand_def]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
    · by_cases hk : k.val < u.length
      · simpa [List.getElem_append_left hk] using mem_cylinder_iff.mp hξu ⟨k.val, hk⟩
      · have hlen : (u ++ [i₀]).length = u.length + 1 := by simp
        have hkeq : k.val = u.length := by omega
        simp [hkeq, i₀]
    · rintro v ⟨hv, hξv⟩
      rw [simpleExpand_def] at hv
      rcases Finset.mem_union.mp hv with hv_er | hv_img
      · exfalso
        exact Finset.ne_of_mem_erase hv_er (hu_uniq v ⟨Finset.mem_of_mem_erase hv_er, hξv⟩)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv_img
        congr 2
        have hlen : u.length < (u ++ [j]).length := by simp
        simpa [i₀] using (mem_cylinder_iff.mp hξv ⟨u.length, hlen⟩).symm
  · refine ⟨u, ⟨?_, hξu⟩, ?_⟩
    · rw [simpleExpand_def]
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huγ, huC⟩)
    · rintro v ⟨hv, hξv⟩
      rw [simpleExpand_def] at hv
      rcases Finset.mem_union.mp hv with hv_er | hv_img
      · exact hu_uniq v ⟨Finset.mem_of_mem_erase hv_er, hξv⟩
      · exfalso
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv_img
        exact huγ (hu_uniq γ ⟨hγ, cylinder_subset_cylinder_of_prefix ⟨[j], rfl⟩ hξv⟩).symm

private def refineLeafWord {d : ℕ} (N : ℕ) (p : Σ u : Word d, Fin (N - u.length) → Fin d) :
    Fin N → Fin d :=
  fun k ↦ if hk : k.val < p.1.length then p.1[k.val]
    else if hk2 : k.val - p.1.length < N - p.1.length then
      p.2 ⟨k.val - p.1.length, hk2⟩
    else ⟨0, by omega⟩

private theorem list_ofFn_refineLeafWord {d : ℕ} {N : ℕ} {u : Word d} (hu : u.length ≤ N)
    (w : Fin (N - u.length) → Fin d) :
    List.ofFn (refineLeafWord N ⟨u, w⟩) = u ++ List.ofFn w := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi₁ _
    simp only [List.getElem_ofFn, refineLeafWord]
    by_cases hi : i < u.length
    · simp [hi, List.getElem_append_left hi]
    · have hi2 : i - u.length < N - u.length := by simp at hi₁; omega
      simp [hi, hi2, List.getElem_append_right (Nat.le_of_not_gt hi)]

/-- Every $d$-ary leaf set satisfies $\sum_{\gamma \in C} \gamma \gamma^* = 1$ in $L_R(1, d)$
(`lem:leaf-set-relations`, forward direction). -/
theorem IsLeafSet.sum_realWord_mul_ghostWord (R : Type*) [CommRing R] {d : ℕ} [NeZero d]
    {C : Finset (Word d)} (hC : IsLeafSet d C) :
    ∑ u ∈ C, realWord R d u * ghostWord R d u = 1 := by
  let N : ℕ := C.sup List.length
  have hlayer : (∑ w : Fin N → Fin d,
      realWord R d (List.ofFn w) * ghostWord R d (List.ofFn w)) = 1 := by
    simpa using (realWord_mul_ghostWord_eq_sum_layer R (d := d) [] [] N).symm
  have hrefine : ∀ u ∈ C,
      realWord R d u * ghostWord R d u =
        ∑ w : Fin (N - u.length) → Fin d,
          realWord R d (u ++ List.ofFn w) * ghostWord R d (u ++ List.ofFn w) :=
    fun u _ ↦ realWord_mul_ghostWord_eq_sum_layer R (d := d) u u (N - u.length)
  rw [Finset.sum_congr rfl hrefine]
  let f : (Σ u : C, (Fin (N - u.1.length) → Fin d)) → (Fin N → Fin d) :=
    fun p ↦ refineLeafWord N ⟨p.1.1, p.2⟩
  have hf_word : ∀ p : Σ u : C, (Fin (N - u.1.length) → Fin d),
      List.ofFn (f p) = p.1.1 ++ List.ofFn p.2 :=
    fun p ↦ list_ofFn_refineLeafWord (Finset.le_sup p.1.2) p.2
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨u₁, hu₁⟩, w₁⟩ ⟨⟨u₂, hu₂⟩, w₂⟩ heq
      have hword : u₁ ++ List.ofFn w₁ = u₂ ++ List.ofFn w₂ := by
        rw [← hf_word ⟨⟨u₁, hu₁⟩, w₁⟩, ← hf_word ⟨⟨u₂, hu₂⟩, w₂⟩, heq]
      let η : CantorSpace d := fun _ ↦ ⟨0, NeZero.pos d⟩
      let ξ : CantorSpace d := prependWord (u₁ ++ List.ofFn w₁) η
      have hξ₁ : ξ ∈ cylinder u₁ :=
        cylinder_subset_cylinder_of_prefix ⟨List.ofFn w₁, rfl⟩ (prependWord_mem_cylinder _ η)
      have hξ₂ : ξ ∈ cylinder u₂ := by
        have hξeq : ξ = prependWord (u₂ ++ List.ofFn w₂) η := by dsimp [ξ]; rw [hword]
        rw [hξeq]
        exact cylinder_subset_cylinder_of_prefix ⟨List.ofFn w₂, rfl⟩
          (prependWord_mem_cylinder _ η)
      have hu12 : u₁ = u₂ := ((isLeafSet_iff.mp hC) ξ).unique ⟨hu₁, hξ₁⟩ ⟨hu₂, hξ₂⟩
      subst hu12
      have hw : List.ofFn w₁ = List.ofFn w₂ := List.append_cancel_left hword
      have hw' : w₁ = w₂ := funext fun k ↦ by
        simpa using congrArg (fun l : Word d ↦ l[k.val]?) hw
      subst hw'; rfl
    · intro y
      let η : CantorSpace d := fun _ ↦ ⟨0, NeZero.pos d⟩
      let ξ : CantorSpace d := prependWord (List.ofFn y) η
      obtain ⟨u, ⟨huC, hξu⟩, _⟩ := (isLeafSet_iff.mp hC) ξ
      have hle : u.length ≤ N := Finset.le_sup huC
      let w : Fin (N - u.length) → Fin d := fun k ↦ y ⟨u.length + k.val, by omega⟩
      refine ⟨⟨⟨u, huC⟩, w⟩, funext fun k ↦ ?_⟩
      simp only [f, refineLeafWord]
      by_cases hk : k.val < u.length
      · simp only [hk, ↓reduceDIte]
        have hkN : k.val < (List.ofFn y).length := by simp
        have h1 := mem_cylinder_iff.mp hξu ⟨k.val, hk⟩
        have h2 := mem_cylinder_iff.mp (prependWord_mem_cylinder (List.ofFn y) η) ⟨k.val, hkN⟩
        simp only [ξ, List.getElem_ofFn] at h1 h2
        rw [← h1, h2]
      · have hk2 : k.val - u.length < N - u.length := by omega
        simp only [hk, hk2, ↓reduceDIte, w]
        congr 1; ext; dsimp only; omega
  calc
    (∑ u ∈ C, ∑ w : Fin (N - u.length) → Fin d,
        realWord R d (u ++ List.ofFn w) * ghostWord R d (u ++ List.ofFn w))
        = ∑ u : C, ∑ w : Fin (N - u.1.length) → Fin d,
            realWord R d (u.1 ++ List.ofFn w) * ghostWord R d (u.1 ++ List.ofFn w) := by
          rw [Finset.sum_coe_sort C (fun u ↦ ∑ w : Fin (N - u.length) → Fin d,
            realWord R d (u ++ List.ofFn w) * ghostWord R d (u ++ List.ofFn w))]
    _ = ∑ p : Σ u : C, (Fin (N - u.1.length) → Fin d),
          realWord R d (List.ofFn (f p)) * ghostWord R d (List.ofFn (f p)) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        rw [hf_word ⟨u, w⟩]
    _ = ∑ y : Fin N → Fin d, realWord R d (List.ofFn y) * ghostWord R d (List.ofFn y) :=
          Fintype.sum_bijective f hf_bij _ _ fun _ ↦ rfl
    _ = 1 := hlayer

/-- `lem:leaf-set-relations` (extended to $d$-ary trees): over a nontrivial ring $K$ with
$2 \le d$, a finite set $C \subseteq \{0, \dots, d-1\}^*$ is a $d$-ary leaf set if and only if
$\gamma^* \delta = \delta_{\gamma, \delta} 1$ for $\gamma, \delta \in C$ and
$\sum_{\gamma \in C} \gamma \gamma^* = 1$. -/
theorem isLeafSet_iff_cuntzKrieger (K : Type*) [CommRing K] [Nontrivial K] {d : ℕ} (hd : 2 ≤ d)
    (C : Finset (Word d)) :
    IsLeafSet d C ↔
      (∀ u ∈ C, ∀ v ∈ C, ghostWord K d u * realWord K d v = if u = v then 1 else 0) ∧
        ∑ u ∈ C, realWord K d u * ghostWord K d u = 1 := by
  have _ : NeZero d := ⟨by omega⟩
  constructor
  · intro hC
    refine ⟨fun u hu v hv ↦ ?_, hC.sum_realWord_mul_ghostWord K⟩
    split_ifs with huv
    · subst huv
      exact ghostWord_mul_realWord_self K d u
    · exact ghostWord_mul_realWord_of_incomparable (hC.prefixIncomparable hu hv huv)
  · rintro ⟨hortho, hsum⟩
    have hincomp : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → PrefixIncomparable u v := by
      intro u hu v hv huv
      have h0 : ghostWord K d u * realWord K d v = 0 := by simpa [huv] using hortho u hu v hv
      rw [prefixIncomparable_iff]
      refine ⟨fun hpref ↦ ?_, fun hpref ↦ ?_⟩
      · obtain ⟨w, rfl⟩ := hpref
        rw [ghostWord_mul_realWord_of_prefix_left] at h0
        exact one_ne_zero (show (1 : leavittAlgebra K d) = 0 by
          rw [← ghostWord_mul_realWord_self K d w, h0, mul_zero])
      · obtain ⟨w, rfl⟩ := hpref
        rw [ghostWord_mul_realWord_of_prefix_right] at h0
        exact one_ne_zero (show (1 : leavittAlgebra K d) = 0 by
          rw [← ghostWord_mul_realWord_self K d w, h0, zero_mul])
    rw [isLeafSet_iff]
    intro ξ
    by_cases hex : ∃ u ∈ C, ξ ∈ cylinder u
    · obtain ⟨u, huC, hξu⟩ := hex
      refine ⟨u, ⟨huC, hξu⟩, fun v ⟨hvC, hξv⟩ ↦ ?_⟩
      by_contra hvu
      exact Set.disjoint_left.mp
        (disjoint_cylinder_of_incomparable (hincomp u huC v hvC (Ne.symm hvu))) hξu hξv
    · exfalso
      push Not at hex
      let N : ℕ := C.sup List.length + 1
      let μ : Word d := List.ofFn fun k : Fin N ↦ ξ k.val
      have hμ_incomp : ∀ u ∈ C, PrefixIncomparable u μ := by
        intro u huC
        have hu_lt : u.length < N := Nat.lt_succ_of_le (Finset.le_sup huC)
        rw [prefixIncomparable_iff]
        refine ⟨fun hpref ↦ hex u huC (mem_cylinder_iff.mpr fun k ↦ ?_), fun hpref ↦ ?_⟩
        · simpa only [μ, List.getElem_ofFn] using (hpref.getElem k.isLt).symm
        · have hle := List.IsPrefix.length_le hpref
          simp only [μ, List.length_ofFn] at hle; omega
      have h1 : (1 : leavittAlgebra K d) = 0 := calc
        (1 : leavittAlgebra K d)
            = ghostWord K d μ * 1 * realWord K d μ := by simp
        _ = ghostWord K d μ * (∑ u ∈ C, realWord K d u * ghostWord K d u) *
              realWord K d μ := by rw [hsum]
        _ = ∑ u ∈ C, (ghostWord K d μ * realWord K d u) *
              (ghostWord K d u * realWord K d μ) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ ?_; simp only [mul_assoc]
        _ = 0 := Finset.sum_eq_zero fun u huC ↦ by
            rw [ghostWord_mul_realWord_of_incomparable (hμ_incomp u huC).symm, zero_mul]
      exact one_ne_zero h1

/-! ### Ordered leaf sets and the matrix-ring isomorphism $\Theta_C$ -/

namespace OrderedLeafSet

theorem word_ne {d n : ℕ} (C : OrderedLeafSet d n) {i j : Fin n} (hij : i ≠ j) :
    C.word i ≠ C.word j :=
  C.injective.ne hij

theorem prefixIncomparable {d n : ℕ} [NeZero d] (C : OrderedLeafSet d n) {i j : Fin n}
    (hij : i ≠ j) : PrefixIncomparable (C.word i) (C.word j) :=
  C.isLeafSet.prefixIncomparable (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    (Finset.mem_image_of_mem _ (Finset.mem_univ j)) (C.word_ne hij)

theorem ghostWord_mul_realWord (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (C : OrderedLeafSet d n) (i j : Fin n) :
    ghostWord R d (C.word i) * realWord R d (C.word j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    exact ghostWord_mul_realWord_of_incomparable (C.prefixIncomparable hij)

theorem sum_realWord_mul_ghostWord (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (C : OrderedLeafSet d n) :
    ∑ i : Fin n, realWord R d (C.word i) * ghostWord R d (C.word i) = 1 := by
  have h := C.isLeafSet.sum_realWord_mul_ghostWord R
  rwa [Finset.sum_image (fun _ _ _ _ h ↦ C.injective h)] at h

/-- Ordered characterization of `lem:leaf-set-relations`: over a nontrivial ring `K` with `2 ≤ d`,
a family `w : Fin n → Word d` satisfies the Cuntz--Krieger relations if and only if it is injective
and its image is a $d$-ary leaf set. -/
theorem cuntzKrieger_iff_orderedLeafSet (K : Type*) [CommRing K] [Nontrivial K] {d n : ℕ}
    (hd : 2 ≤ d) (w : Fin n → Word d) :
    ((∀ i j : Fin n, ghostWord K d (w i) * realWord K d (w j) = if i = j then 1 else 0) ∧
      ∑ i : Fin n, realWord K d (w i) * ghostWord K d (w i) = 1) ↔
      Function.Injective w ∧ IsLeafSet d (Finset.univ.image w) := by
  have _ : NeZero d := ⟨by omega⟩
  constructor
  · rintro ⟨hortho, hsum⟩
    have hinj : Function.Injective w := by
      intro i j hij; by_contra hne
      exact one_ne_zero (show (1 : leavittAlgebra K d) = 0 by simpa [hij, hne] using hortho i j)
    refine ⟨hinj, (isLeafSet_iff_cuntzKrieger K hd (Finset.univ.image w)).mpr ⟨?_, ?_⟩⟩
    · intro u hu v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      rw [hortho i j]; simp [hinj.eq_iff]
    · rwa [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  · rintro ⟨hinj, hleaf⟩
    let C : OrderedLeafSet d n := ⟨w, hinj, hleaf⟩
    exact ⟨C.ghostWord_mul_realWord K, C.sum_realWord_mul_ghostWord K⟩

/-- Any finite injective family of pairwise prefix-incomparable words extends to an ordered
$d$-ary leaf set (`lem:extend-antichain`, ordered form). -/
theorem exists_extension {d m : ℕ} (f : Fin m → Word d) (hf_inj : Function.Injective f)
    (hf_incomp : ∀ i j : Fin m, i ≠ j → PrefixIncomparable (f i) (f j)) :
    ∃ (n : ℕ) (C : OrderedLeafSet d n) (ι : Fin m ↪ Fin n), ∀ i : Fin m, C.word (ι i) = f i := by
  let F : Finset (Word d) := Finset.univ.image f
  obtain ⟨C₀, hFC₀, hC₀⟩ := exists_isLeafSet_superset_of_antichain F (by
    intro u hu v hv huv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    exact hf_incomp i j fun h ↦ huv (congrArg f h))
  let e : C₀ ≃ Fin C₀.card := (Fintype.equivFin C₀).trans (finCongr (Fintype.card_coe C₀))
  let C : OrderedLeafSet d C₀.card :=
    { word := fun k ↦ (e.symm k).1
      injective := fun a b h ↦ e.symm.injective (Subtype.ext h)
      isLeafSet := by
        have himg : Finset.univ.image (fun k : Fin C₀.card ↦ (e.symm k).1) = C₀ := by
          ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e.symm k).2, fun hw ↦ ⟨e ⟨w, hw⟩, by simp⟩⟩
        rwa [himg] }
  let ι : Fin m ↪ Fin C₀.card :=
    { toFun := fun i ↦ e ⟨f i, hFC₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
      inj' := fun i j h ↦ hf_inj (congrArg Subtype.val (e.injective h)) }
  exact ⟨C₀.card, C, ι, fun i ↦ congrArg Subtype.val (e.symm_apply_apply _)⟩

/-- The canonical first-level $d$-petal ordered leaf set $(a_0, \dots, a_{d-1})$. -/
def petals (d : ℕ) : OrderedLeafSet d d where
  word i := [i]
  injective i j h := List.singleton_inj.mp h
  isLeafSet := by
    have himg : Finset.univ.image (fun i : Fin d ↦ ([i] : Word d)) =
        Finset.univ.image (fun w : Fin 1 → Fin d ↦ List.ofFn w) := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨fun _ ↦ i, by simpa using hi⟩,
        fun ⟨w, hw⟩ ↦ ⟨w 0, by simpa using hw⟩⟩
    rw [himg]; exact isLeafSet_layer d 1

@[simp]
theorem petals_word {d : ℕ} (i : Fin d) : (petals d).word i = [i] := by
  rw [petals]

end OrderedLeafSet

/-! ### The unital $K$-algebra isomorphism $\Theta_C : M_n(L_d) \simeq_K L_d$ -/

/-- The forward map $\Theta_C(X) = \sum_{i, j} \gamma_i X_{ij} \gamma_j^*$ of
`prop:theta-isomorphism`. -/
noncomputable def thetaFun (R : Type*) [CommRing R] {d n : ℕ} (C : OrderedLeafSet d n)
    (X : Matrix (Fin n) (Fin n) (leavittAlgebra R d)) : leavittAlgebra R d :=
  ∑ i : Fin n, ∑ j : Fin n,
    realWord R d (C.word i) * X i j * ghostWord R d (C.word j)

/-- The inverse map $\Theta_C^{-1}(x) = (\gamma_i^* x \gamma_j)_{i, j}$ of
`prop:theta-isomorphism`. -/
noncomputable def thetaInvFun (R : Type*) [CommRing R] {d n : ℕ} (C : OrderedLeafSet d n)
    (x : leavittAlgebra R d) : Matrix (Fin n) (Fin n) (leavittAlgebra R d) :=
  Matrix.of fun i j ↦ ghostWord R d (C.word i) * x * realWord R d (C.word j)

/-- `prop:theta-isomorphism` (for arbitrary $d \ge 1$): for every ordered $d$-ary leaf set
$C = (\gamma_0, \dots, \gamma_{n-1})$, $\Theta_C : M_n(L_R(1, d)) \simeq_R L_R(1, d)$ is a unital
$R$-algebra isomorphism. -/
noncomputable def thetaAlgEquiv (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (C : OrderedLeafSet d n) :
    Matrix (Fin n) (Fin n) (leavittAlgebra R d) ≃ₐ[R] leavittAlgebra R d where
  toFun := thetaFun R C
  invFun := thetaInvFun R C
  left_inv X := by
    ext r s
    simp only [thetaInvFun, thetaFun, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp only [← mul_assoc, OrderedLeafSet.ghostWord_mul_realWord, ↓reduceIte, one_mul]
        simp only [mul_assoc, OrderedLeafSet.ghostWord_mul_realWord, ↓reduceIte, mul_one]
      · intro j _ hjs
        simp only [mul_assoc, OrderedLeafSet.ghostWord_mul_realWord, hjs, ↓reduceIte, mul_zero]
      · exact fun hs ↦ absurd (Finset.mem_univ s) hs
    · intro i _ hir
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [← mul_assoc, OrderedLeafSet.ghostWord_mul_realWord, hir.symm, ↓reduceIte, zero_mul]
    · exact fun hr ↦ absurd (Finset.mem_univ r) hr
  right_inv x := by
    simp only [thetaFun, thetaInvFun, Matrix.of_apply]
    have h1 : ∀ i j : Fin n,
        realWord R d (C.word i) * (ghostWord R d (C.word i) * x * realWord R d (C.word j)) *
          ghostWord R d (C.word j) =
        (realWord R d (C.word i) * ghostWord R d (C.word i)) * x *
          (realWord R d (C.word j) * ghostWord R d (C.word j)) := fun i j ↦ by simp only [mul_assoc]
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul,
      OrderedLeafSet.sum_realWord_mul_ghostWord, one_mul, mul_one]
  map_mul' X Y := by
    simp only [thetaFun, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext k; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    symm
    rw [Finset.sum_eq_single l]
    · have hassoc : realWord R d (C.word i) * X i l * ghostWord R d (C.word l) *
          (realWord R d (C.word l) * Y l j * ghostWord R d (C.word j)) =
          realWord R d (C.word i) * X i l *
            (ghostWord R d (C.word l) * realWord R d (C.word l)) *
            Y l j * ghostWord R d (C.word j) := by simp only [mul_assoc]
      rw [hassoc, OrderedLeafSet.ghostWord_mul_realWord, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        mul_one]
      simp only [mul_assoc]
    · intro b _ hbl
      have hassoc : realWord R d (C.word i) * X i b * ghostWord R d (C.word b) *
          (realWord R d (C.word l) * Y l j * ghostWord R d (C.word j)) =
          realWord R d (C.word i) * X i b *
            (ghostWord R d (C.word b) * realWord R d (C.word l)) *
            Y l j * ghostWord R d (C.word j) := by simp only [mul_assoc]
      rw [hassoc, OrderedLeafSet.ghostWord_mul_realWord,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hbl), mul_zero, zero_mul, zero_mul]
    · exact fun hl ↦ absurd (Finset.mem_univ l) hl
  map_add' X Y := by
    simp only [thetaFun, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  commutes' r := by
    simp only [thetaFun, Matrix.algebraMap_eq_diagonal]
    have hdiag : ∀ i : Fin n,
        (∑ j : Fin n, realWord R d (C.word i) *
          Matrix.diagonal (algebraMap R (Fin n → leavittAlgebra R d) r) i j *
          ghostWord R d (C.word j)) =
        algebraMap R (leavittAlgebra R d) r *
          (realWord R d (C.word i) * ghostWord R d (C.word i)) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.diagonal_apply_eq, Pi.algebraMap_apply, Algebra.commutes, mul_assoc]
      · intro j _ hij
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hij), mul_zero, zero_mul]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    simp_rw [hdiag]
    rw [← Finset.mul_sum, OrderedLeafSet.sum_realWord_mul_ghostWord, mul_one]

@[simp]
theorem thetaAlgEquiv_apply (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (C : OrderedLeafSet d n) (X : Matrix (Fin n) (Fin n) (leavittAlgebra R d)) :
    thetaAlgEquiv R C X =
      ∑ i : Fin n, ∑ j : Fin n, realWord R d (C.word i) * X i j * ghostWord R d (C.word j) := by
  rw [thetaAlgEquiv]; rfl

@[simp]
theorem thetaAlgEquiv_symm_apply (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (C : OrderedLeafSet d n) (x : leavittAlgebra R d) (i j : Fin n) :
    (thetaAlgEquiv R C).symm x i j = ghostWord R d (C.word i) * x * realWord R d (C.word j) := by
  rw [thetaAlgEquiv]; rfl

/-- The group isomorphism $\GL_n(L_R(1, d)) \simeq L_R(1, d)^\times$ induced by $\Theta_C$. -/
noncomputable def thetaUnitsEquiv (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (C : OrderedLeafSet d n) :
    GL (Fin n) (leavittAlgebra R d) ≃* (leavittAlgebra R d)ˣ :=
  Units.mapEquiv (thetaAlgEquiv R C).toRingEquiv.toMulEquiv

@[simp]
theorem coe_thetaUnitsEquiv_apply (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (C : OrderedLeafSet d n) (U : GL (Fin n) (leavittAlgebra R d)) :
    ((thetaUnitsEquiv R C U : (leavittAlgebra R d)ˣ) : leavittAlgebra R d) =
      thetaAlgEquiv R C (U : Matrix (Fin n) (Fin n) (leavittAlgebra R d)) := by
  rw [thetaUnitsEquiv]; rfl

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness instantiating `OrderedLeafSet.petals 2`, `thetaAlgEquiv ℚ`, and
`exists_isLeafSet_superset_of_antichain` on `{[0, 0], [1]}`. -/
theorem witness_leafSets_and_theta :
    Nonempty (Matrix (Fin 2) (Fin 2) (leavittAlgebra ℚ 2) ≃ₐ[ℚ] leavittAlgebra ℚ 2) ∧
      ∃ C : Finset (Word 2), {[0, 0], [1]} ⊆ C ∧ IsLeafSet 2 C := by
  refine ⟨⟨thetaAlgEquiv ℚ (OrderedLeafSet.petals 2)⟩,
    exists_isLeafSet_superset_of_antichain ({[0, 0], [1]} : Finset (Word 2)) ?_⟩
  intro u hu v hv huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rw [prefixIncomparable_iff]
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · decide
  · decide
  · exact absurd rfl huv

end Papers.arxiv_2607_10351

end

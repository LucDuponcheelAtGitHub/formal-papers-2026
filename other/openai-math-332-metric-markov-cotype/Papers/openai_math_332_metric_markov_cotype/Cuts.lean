module

public import Papers.openai_math_332_metric_markov_cotype.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Finite Cuts and Reconstruction in `ℓ₁`

Formalization of Section 2 (Lemma 2.1, Eqs. (2.1)–(2.5), `main.tex:190-268`) of OpenAI,
*"Metric Markov Cotype Two of `ℓ₁`"* (October 5, 2026), together with the pointwise coordinate
threshold decomposition for the median of three vectors used in Subsection 5.3 (`main.tex:574-588`).

## Main definitions

- `realMedian`: the median of three real numbers.
- `cutBase`, `cutVec`, `cutSet`, `cutWeight`, `cutIndicator`, `cutMap`: the explicit cut vectors,
  positive-weight cut family `ℬ`, weights `w_B = ‖b_B‖₁`, binary indicators `z_i(B)`, and affine
  reconstruction map `T : (ℬ → ℝ) →ᵃ[ℝ] ℓ₁` (Eqs. (2.4)–(2.5), `main.tex:225-243`).

## Main results

- `cutMap_apply_cutIndicator`: `T(z_i) = x_i` (Eq. (2.1), `main.tex:214`).
- `dist_eq_weightedL1Norm_cutIndicator`, `dist_eq_weightedHilbertSq_cutIndicator`:
  `‖x_i - x_j‖₁ = ‖z_i - z_j‖_{1,w} = ‖z_i - z_j‖_H²` (Eq. (2.2), `main.tex:215-216`).
- `dist_cutMap_le_weightedL1Norm`: `‖T(u) - T(u')‖₁ ≤ ‖u - u'‖_{1,w}` (Eq. (2.3),
  `main.tex:218-219`).
- `exists_finite_cut_representation`: Lemma 2.1 (`main.tex:200-222`).
- `realMedian_eq_cut_sum`: pointwise threshold decomposition of the median of three coordinates
  (`main.tex:580-588`).
-/

open scoped BigOperators ENNReal

namespace Papers.openai_math_332_metric_markov_cotype

/-! ### Private one-dimensional upper-cut calculus -/

private noncomputable def coordCutGap {n : ℕ} (f : Fin n → ℝ) (B : Finset (Fin n)) : ℝ :=
  if hB : B.Nonempty ∧ Bᶜ.Nonempty then
    max (B.inf' hB.left f - Bᶜ.sup' hB.right f) 0
  else
    0

private lemma coordCutGap_nonneg {n : ℕ} (f : Fin n → ℝ) (B : Finset (Fin n)) :
    0 ≤ coordCutGap f B := by
  unfold coordCutGap
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

private lemma coordCutGap_le_two_mul_sum_abs {n : ℕ} (f : Fin n → ℝ) (B : Finset (Fin n)) :
    coordCutGap f B ≤ 2 * ∑ i, |f i| := by
  unfold coordCutGap
  split_ifs with hB
  · refine max_le ?_ (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ abs_nonneg (f i)))
    obtain ⟨i₀, hi₀⟩ := hB.left
    obtain ⟨j₀, hj₀⟩ := hB.right
    have hinf : B.inf' hB.left f ≤ f i₀ := Finset.inf'_le f hi₀
    have hsup : f j₀ ≤ Bᶜ.sup' hB.right f := Finset.le_sup' f hj₀
    have hi_le : |f i₀| ≤ ∑ i, |f i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (f i)) (Finset.mem_univ i₀)
    have hj_le : |f j₀| ≤ ∑ i, |f i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (f i)) (Finset.mem_univ j₀)
    linarith [le_abs_self (f i₀), neg_le_abs (f j₀)]
  · exact mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ abs_nonneg (f i))

private lemma inf'_abs_le_sum_abs {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    |Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f| ≤ ∑ i, |f i| := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f
  rw [hi₀]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (f i)) (Finset.mem_univ i₀)

private lemma coordCutGap_pos_iff {n : ℕ} (f : Fin n → ℝ) (B : Finset (Fin n)) :
    0 < coordCutGap f B ↔
      ∃ hB : B.Nonempty ∧ Bᶜ.Nonempty, Bᶜ.sup' hB.right f < B.inf' hB.left f := by
  unfold coordCutGap
  split_ifs with hB
  · simp [hB, sub_pos]
  · simp [hB]

private lemma upper_cut_representation_one_dim {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    let univNe : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let v : ℝ := Finset.univ.inf' univNe f
    (∀ i : Fin n, v + ∑ B : Finset (Fin n), (if i ∈ B then (1 : ℝ) else 0) * coordCutGap f B =
      f i) ∧
    (∀ i j : Fin n, |f i - f j| =
      ∑ B : Finset (Fin n),
        |(if i ∈ B then (1 : ℝ) else 0) - (if j ∈ B then (1 : ℝ) else 0)| * coordCutGap f B) ∧
    (∀ i₁ i₂ i₃ : Fin n,
      max (min (f i₁) (f i₂)) (min (max (f i₁) (f i₂)) (f i₃)) =
        v + ∑ B : Finset (Fin n),
          (if 2 ≤ (if i₁ ∈ B then 1 else 0) + (if i₂ ∈ B then 1 else 0) +
              (if i₃ ∈ B then (1 : ℕ) else 0)
            then (1 : ℝ) else 0) * coordCutGap f B) ∧
    ((∀ B : Finset (Fin n), coordCutGap f B = 0) → ∀ i j : Fin n, f i = f j) := by
  classical
  let univNe : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let v : ℝ := Finset.univ.inf' univNe f
  let vals : Finset ℝ := Finset.univ.image f
  let L : List ℝ := vals.sort (· ≤ ·)
  have hL_nodup : L.Nodup := vals.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) :=
    ((vals.pairwise_sort (· ≤ ·)).and hL_nodup).imp fun h ↦ lt_of_le_of_ne h.left h.right
  have hL_mem : ∀ a : ℝ, a ∈ L ↔ a ∈ vals := fun a ↦ vals.mem_sort (· ≤ ·)
  have hvals_ne : vals.Nonempty := univNe.image f
  have hL_pos : 0 < L.length := List.length_pos_iff.2 (by
    intro hnil
    obtain ⟨a, ha⟩ := hvals_ne
    exact absurd ((hL_mem a).2 ha) (by simp [hnil]))
  let cutAt : ℕ → Finset (Fin n) := fun r ↦
    if hr : r + 1 < L.length then Finset.univ.filter (fun i ↦ L[r + 1] ≤ f i) else ∅
  have hL_mono : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), a < b → L[a] < L[b] :=
    fun ha hb hab ↦ List.pairwise_iff_getElem.1 hL_sorted _ _ ha hb hab
  have hL_mono_le : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a ≤ b → L[a] ≤ L[b] := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hL_mono ha hb hlt).le
  have hv_eq : v = L[0] := by
    apply le_antisymm
    · have hmem : L[0] ∈ vals := (hL_mem L[0]).1 (List.getElem_mem hL_pos)
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hmem
      exact hi ▸ Finset.inf'_le f (Finset.mem_univ i)
    · refine Finset.le_inf' univNe f fun i _ ↦ ?_
      have hi : f i ∈ L := (hL_mem (f i)).2 (Finset.mem_image_of_mem f (Finset.mem_univ i))
      obtain ⟨p, hp, hpeq⟩ := List.getElem_of_mem hi
      rw [← hpeq]
      exact hL_mono_le hL_pos hp (Nat.zero_le p)
  have hgap_at : ∀ r (hr : r + 1 < L.length), coordCutGap f (cutAt r) = L[r + 1] - L[r] := by
    intro r hr
    have hr0 : r < L.length := Nat.lt_of_succ_lt hr
    obtain ⟨iTop, _, hiTop⟩ :=
      Finset.mem_image.1 ((hL_mem L[r + 1]).1 (List.getElem_mem hr))
    obtain ⟨iBot, _, hiBot⟩ :=
      Finset.mem_image.1 ((hL_mem L[r]).1 (List.getElem_mem hr0))
    have hlt : L[r] < L[r + 1] := hL_mono hr0 hr (Nat.lt_succ_self r)
    have hcut_eq : cutAt r = Finset.univ.filter (fun i ↦ L[r + 1] ≤ f i) := by simp [cutAt, hr]
    have hne1 : (cutAt r).Nonempty := ⟨iTop, by simp [hcut_eq, hiTop]⟩
    have hne2 : (cutAt r)ᶜ.Nonempty := ⟨iBot, by simp [hcut_eq, hiBot, hlt]⟩
    have hinf : (cutAt r).inf' hne1 f = L[r + 1] := by
      apply le_antisymm
      · exact hiTop ▸ Finset.inf'_le f (by simp [hcut_eq, hiTop])
      · refine Finset.le_inf' hne1 f fun i hi ↦ ?_
        simp only [hcut_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi
    have hsup : (cutAt r)ᶜ.sup' hne2 f = L[r] := by
      apply le_antisymm
      · refine Finset.sup'_le hne2 f fun i hi ↦ ?_
        simp only [hcut_eq, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le] at hi
        obtain ⟨p, hp, hpeq⟩ :=
          List.getElem_of_mem ((hL_mem (f i)).2 (Finset.mem_image_of_mem f (Finset.mem_univ i)))
        rw [← hpeq] at hi ⊢
        have hpr : p < r + 1 := by
          by_contra hge
          push Not at hge
          exact not_lt_of_ge (hL_mono_le hr hp hge) hi
        exact hL_mono_le hp hr0 (Nat.lt_succ_iff.1 hpr)
      · exact hiBot ▸ Finset.le_sup' f (by simp [hcut_eq, hiBot, hlt])
    unfold coordCutGap
    simp only [hinf, hsup, hlt.le, sub_nonneg, max_eq_left, hne1, hne2, and_self, ↓reduceDIte]
  have hcut_inj : Set.InjOn cutAt (Finset.range (L.length - 1)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hr₁' : r₁ + 1 < L.length := by simp only [Finset.coe_range, Set.mem_Iio] at hr₁; omega
    have hr₂' : r₂ + 1 < L.length := by simp only [Finset.coe_range, Set.mem_Iio] at hr₂; omega
    by_contra hne
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this hr₂ hr₁ heq.symm hr₂' hr₁' (Ne.symm hne) (by omega)
    obtain ⟨i, _, hi⟩ :=
      Finset.mem_image.1 ((hL_mem L[r₁ + 1]).1 (List.getElem_mem hr₁'))
    have hmem₁ : i ∈ cutAt r₁ := by simp [cutAt, hr₁', hi]
    have hmem₂ : i ∈ cutAt r₂ := heq ▸ hmem₁
    simp only [cutAt, hr₂', ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, hi] at hmem₂
    exact not_lt_of_ge hmem₂ (hL_mono hr₁' hr₂' (Nat.succ_lt_succ hlt))
  have hgap_zero_outside : ∀ B : Finset (Fin n),
      B ∉ (Finset.range (L.length - 1)).image cutAt → coordCutGap f B = 0 := by
    intro B hBnot
    by_contra hne
    have hpos : 0 < coordCutGap f B := lt_of_le_of_ne (coordCutGap_nonneg f B) (Ne.symm hne)
    obtain ⟨hB, hlt⟩ := (coordCutGap_pos_iff f B).1 hpos
    obtain ⟨iMin, _, hiMin⟩ := Finset.exists_mem_eq_inf' hB.left f
    obtain ⟨p, hp, hpeq⟩ :=
      List.getElem_of_mem ((hL_mem (f iMin)).2 (Finset.mem_image_of_mem f (Finset.mem_univ iMin)))
    have hp_pos : 0 < p := by
      by_contra hp0
      have hpz : p = 0 := by omega
      subst hpz
      obtain ⟨j, hj⟩ := hB.right
      have hj_ge : L[0] ≤ f j := hv_eq ▸ Finset.inf'_le f (Finset.mem_univ j)
      have hj_le : f j ≤ Bᶜ.sup' hB.right f := Finset.le_sup' f hj
      linarith [hiMin, hpeq]
    refine hBnot (Finset.mem_image.2 ⟨p - 1, Finset.mem_range.2 (by omega), ?_⟩)
    have hp' : p - 1 + 1 < L.length := by omega
    have hidx : p - 1 + 1 = p := by omega
    ext i
    have hmem_iff : i ∈ cutAt (p - 1) ↔ B.inf' hB.left f ≤ f i := by
      dsimp only [cutAt]
      split_ifs
      simp [hidx, hpeq, hiMin]
    rw [hmem_iff]
    constructor
    · intro hi
      by_contra hiB
      exact not_lt_of_ge (hi.trans (Finset.le_sup' f (Finset.mem_compl.2 hiB))) hlt
    · intro hi
      exact Finset.inf'_le f hi
  have hsum_eq : ∀ g : Finset (Fin n) → ℝ,
      ∑ B : Finset (Fin n), g B * coordCutGap f B =
        ∑ r ∈ Finset.range (L.length - 1), g (cutAt r) * coordCutGap f (cutAt r) := by
    intro g
    rw [← Finset.sum_subset (Finset.subset_univ ((Finset.range (L.length - 1)).image cutAt))]
    · exact Finset.sum_image hcut_inj
    · intro B _ hBnot
      simp [hgap_zero_outside B hBnot]
  have htelescope : ∀ p (hp : p < L.length),
      v + ∑ r ∈ Finset.range (L.length - 1),
        (if r + 1 ≤ p then (1 : ℝ) else 0) * coordCutGap f (cutAt r) = L[p] := by
    intro p hp
    have hsub : Finset.range p ⊆ Finset.range (L.length - 1) := by
      intro r hr
      simp only [Finset.mem_range] at hr ⊢
      omega
    have htel : ∀ k (hk : k < L.length),
        L[0] + ∑ r ∈ Finset.range k,
          (L.getD (r + 1) 0 - L.getD r 0) = L[k] := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          rw [Finset.sum_range_succ, ← add_assoc, ih (Nat.lt_of_succ_lt hk)]
          simp [List.getD_eq_getElem?_getD, hk, Nat.lt_of_succ_lt hk]
    have hgetD : ∑ r ∈ Finset.range p, coordCutGap f (cutAt r) =
        ∑ r ∈ Finset.range p, (L.getD (r + 1) 0 - L.getD r 0) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrp : r < p := Finset.mem_range.1 hr
      rw [hgap_at r (by omega)]
      simp [List.getD_eq_getElem?_getD, show r + 1 < L.length by omega, show r < L.length by omega]
    have hrew' : ∑ r ∈ Finset.range (L.length - 1),
        (if r + 1 ≤ p then (1 : ℝ) else 0) * coordCutGap f (cutAt r) =
        ∑ r ∈ Finset.range p, coordCutGap f (cutAt r) := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrp : r < p := Finset.mem_range.1 hr
        simp only [Nat.succ_le_of_lt hrp, ↓reduceIte, one_mul]
      · intro r _ hrnot
        have : ¬ r + 1 ≤ p := by simp only [Finset.mem_range] at hrnot; omega
        simp [this]
    rw [hv_eq, hrew', hgetD, htel p hp]
  have hmem_cut : ∀ (i : Fin n) (r : ℕ) (hr : r + 1 < L.length) (p : ℕ) (hp : p < L.length),
      L[p] = f i → (i ∈ cutAt r ↔ r + 1 ≤ p) := by
    intro i r hr p hp hpi
    simp only [cutAt, hr, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, ← hpi]
    constructor
    · intro hle
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hle (hL_mono hp hr hlt)
    · exact hL_mono_le hr hp
  have hrecon : ∀ i : Fin n,
      v + ∑ B : Finset (Fin n), (if i ∈ B then (1 : ℝ) else 0) * coordCutGap f B = f i := by
    intro i
    obtain ⟨p, hp, hpeq⟩ :=
      List.getElem_of_mem ((hL_mem (f i)).2 (Finset.mem_image_of_mem f (Finset.mem_univ i)))
    rw [hsum_eq]
    have hc : ∀ r ∈ Finset.range (L.length - 1),
        (if i ∈ cutAt r then (1 : ℝ) else 0) * coordCutGap f (cutAt r) =
          (if r + 1 ≤ p then (1 : ℝ) else 0) * coordCutGap f (cutAt r) := by
      intro r hr
      have hr' : r + 1 < L.length := by simp only [Finset.mem_range] at hr; omega
      simp [hmem_cut i r hr' p hp hpeq]
    rw [Finset.sum_congr rfl hc, htelescope p hp, hpeq]
  refine ⟨hrecon, ?_, ?_, ?_⟩
  · intro i j
    wlog hij : f j ≤ f i generalizing i j
    · rw [abs_sub_comm, this j i (le_of_not_ge hij)]
      exact Finset.sum_congr rfl fun B _ ↦ by rw [abs_sub_comm]
    rw [abs_of_nonneg (sub_nonneg.2 hij)]
    have hdiff : f i - f j = ∑ B : Finset (Fin n),
        ((if i ∈ B then (1 : ℝ) else 0) - (if j ∈ B then (1 : ℝ) else 0)) * coordCutGap f B := by
      conv_lhs => rw [← hrecon i, ← hrecon j]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun B _ ↦ (sub_mul _ _ _).symm
    rw [hdiff, hsum_eq, hsum_eq]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' : r + 1 < L.length := by simp only [Finset.mem_range] at hr; omega
    have himp : j ∈ cutAt r → i ∈ cutAt r := by
      simp only [cutAt, hr', ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h ↦ h.trans hij
    by_cases hj : j ∈ cutAt r
    · simp [hj, himp hj]
    · by_cases hi : i ∈ cutAt r <;> simp [hi, hj]
  · intro i₁ i₂ i₃
    let m : ℝ := max (min (f i₁) (f i₂)) (min (max (f i₁) (f i₂)) (f i₃))
    have hm_mem : m = f i₁ ∨ m = f i₂ ∨ m = f i₃ := by
      dsimp only [m]
      rcases le_total (f i₁) (f i₂) with h12 | h12 <;>
        rcases le_total (f i₂) (f i₃) with h23 | h23 <;>
        rcases le_total (f i₁) (f i₃) with h13 | h13 <;>
        simp [h12, h23, h13]
    have hm_vals : m ∈ vals := by
      rcases hm_mem with h | h | h <;> rw [h]
      all_goals exact Finset.mem_image_of_mem f (Finset.mem_univ _)
    obtain ⟨pm, hpm, hpmeq⟩ := List.getElem_of_mem ((hL_mem m).2 hm_vals)
    have hthresh : ∀ a : ℝ, a ≤ m ↔
        2 ≤ (if a ≤ f i₁ then 1 else 0) + (if a ≤ f i₂ then 1 else 0) +
          (if a ≤ f i₃ then (1 : ℕ) else 0) := by
      intro a
      dsimp only [m]
      by_cases h1 : a ≤ f i₁ <;> by_cases h2 : a ≤ f i₂ <;> by_cases h3 : a ≤ f i₃ <;>
        simp [h1, h2, h3, le_max_iff, le_min_iff]
    rw [hsum_eq]
    have hc : ∀ r ∈ Finset.range (L.length - 1),
        (if 2 ≤ (if i₁ ∈ cutAt r then 1 else 0) + (if i₂ ∈ cutAt r then 1 else 0) +
            (if i₃ ∈ cutAt r then (1 : ℕ) else 0) then (1 : ℝ) else 0) *
            coordCutGap f (cutAt r) =
          (if r + 1 ≤ pm then (1 : ℝ) else 0) * coordCutGap f (cutAt r) := by
      intro r hr
      have hr' : r + 1 < L.length := by simp only [Finset.mem_range] at hr; omega
      have hcond : (2 ≤ (if i₁ ∈ cutAt r then 1 else 0) + (if i₂ ∈ cutAt r then 1 else 0) +
          (if i₃ ∈ cutAt r then (1 : ℕ) else 0)) ↔ r + 1 ≤ pm := by
        simp only [cutAt, hr', ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hthresh L[r + 1], ← hpmeq]
        constructor
        · intro hle
          by_contra hlt
          push Not at hlt
          exact not_lt_of_ge hle (hL_mono hpm hr' hlt)
        · exact hL_mono_le hr' hpm
      simp [hcond]
    rw [Finset.sum_congr rfl hc, htelescope pm hpm, hpmeq]
  · intro hall i j
    rw [← hrecon i, ← hrecon j]
    simp [hall]

public section

/-- Coordinatewise median of three real numbers (`main.tex:573-574`). -/
def realMedian (a b c : ℝ) : ℝ :=
  max (min a b) (min (max a b) c)

theorem abs_realMedian_le (a b c : ℝ) : |realMedian a b c| ≤ |a| + |b| + |c| := by
  unfold realMedian
  rcases le_total a b with h12 | h12 <;>
    rcases le_total b c with h23 | h23 <;>
    rcases le_total a c with h13 | h13 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h12, h23, h13] <;>
    linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]

theorem realMedian_self (a : ℝ) : realMedian a a a = a := by
  simp [realMedian]

/-- The basepoint vector `v(k) = min_i x_i(k)` in `ℓ₁` (`main.tex:225`). -/
noncomputable def cutBase {n : ℕ} (hn : 0 < n) (x : Fin n → ellOneReal) : ellOneReal :=
  ⟨fun k ↦ Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ x i k), by
    change Memℓp _ 1
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun k ↦ inf'_abs_le_sum_abs hn fun i ↦ x i k) ?_
    exact summable_sum fun i _ ↦ by
      have hi := (lp.memℓp (x i)).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
      simpa using hi⟩

theorem cutBase_apply {n : ℕ} (hn : 0 < n) (x : Fin n → ellOneReal) (k : ℕ) :
    cutBase hn x k = Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ x i k) := by
  rfl

/-- The nonnegative cut vector `b_B ∈ ℓ₁` defined by Eq. (2.4) (`main.tex:228-231`). -/
noncomputable def cutVec {n : ℕ} (x : Fin n → ellOneReal) (B : Finset (Fin n)) : ellOneReal :=
  ⟨fun k ↦ coordCutGap (fun i ↦ x i k) B, by
    change Memℓp _ 1
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    refine Summable.of_nonneg_of_le (f := fun k ↦ 2 * ∑ i, |x i k|)
      (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) ?_
    · rw [abs_of_nonneg (coordCutGap_nonneg _ _)]
      exact coordCutGap_le_two_mul_sum_abs (fun i ↦ x i k) B
    · exact (summable_sum fun i _ ↦ by
        have hi := (lp.memℓp (x i)).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
        simpa using hi).mul_left 2⟩

theorem cutVec_nonneg {n : ℕ} (x : Fin n → ellOneReal) (B : Finset (Fin n)) (k : ℕ) :
    0 ≤ cutVec x B k :=
  coordCutGap_nonneg (fun i ↦ x i k) B

theorem norm_cutVec_eq_tsum {n : ℕ} (x : Fin n → ellOneReal) (B : Finset (Fin n)) :
    ‖cutVec x B‖ = ∑' k : ℕ, cutVec x B k := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one, Real.norm_eq_abs]
  exact tsum_congr fun k ↦ abs_of_nonneg (cutVec_nonneg x B k)

theorem cutVec_summable {n : ℕ} (x : Fin n → ellOneReal) (B : Finset (Fin n)) :
    Summable (fun k : ℕ ↦ cutVec x B k) := by
  have h := (lp.memℓp (cutVec x B)).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at h
  exact h.congr fun k ↦ abs_of_nonneg (cutVec_nonneg x B k)

/-- The finite set `ℬ` of cuts with strictly positive weight `‖b_B‖₁ > 0` (`main.tex:237-239`). -/
noncomputable def cutSet {n : ℕ} (x : Fin n → ellOneReal) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun B ↦ 0 < ‖cutVec x B‖

/-- Positive cut weight `w_B = ‖b_B‖₁` for `B ∈ ℬ` (`main.tex:237`). -/
noncomputable def cutWeight {n : ℕ} (x : Fin n → ellOneReal) (B : cutSet x) : ℝ :=
  ‖cutVec x B.val‖

theorem cutWeight_pos {n : ℕ} (x : Fin n → ellOneReal) (B : cutSet x) :
    0 < cutWeight x B := by
  classical
  exact (Finset.mem_filter.1 B.property).right

/-- Binary indicator encoding `z_i(B) = 1_{i ∈ B}` in Eq. (2.5) (`main.tex:241`). -/
@[expose]
def cutIndicator {n : ℕ} (x : Fin n → ellOneReal) (i : Fin n) (B : cutSet x) : ℝ :=
  if i ∈ B.val then 1 else 0

theorem cutIndicator_binary {n : ℕ} (x : Fin n → ellOneReal) (i : Fin n) (B : cutSet x) :
    cutIndicator x i B = 0 ∨ cutIndicator x i B = 1 := by
  unfold cutIndicator
  split_ifs <;> simp

/-- Affine reconstruction map `T(u) = v + ∑_{B ∈ ℬ} u_B b_B` in Eq. (2.5) (`main.tex:242`). -/
noncomputable def cutMap {n : ℕ} (hn : 0 < n) (x : Fin n → ellOneReal) :
    (cutSet x → ℝ) →ᵃ[ℝ] ellOneReal :=
  let lin : (cutSet x → ℝ) →ₗ[ℝ] ellOneReal :=
    { toFun v := ∑ B : cutSet x, v B • cutVec x B.val
      map_add' u₁ u₂ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' c v := by simp [Finset.smul_sum, smul_smul] }
  { toFun u := cutBase hn x + lin u
    linear := lin
    map_vadd' v p := by
      simp only [vadd_eq_add, map_add]
      abel }

theorem cutMap_apply {n : ℕ} (hn : 0 < n) (x : Fin n → ellOneReal) (u : cutSet x → ℝ) :
    cutMap hn x u = cutBase hn x + ∑ B : cutSet x, u B • cutVec x B.val := by
  rfl

private lemma cutVec_eq_zero_of_notMem {n : ℕ} (x : Fin n → ellOneReal)
    {B : Finset (Fin n)} (hB : B ∉ cutSet x) (k : ℕ) : cutVec x B k = 0 := by
  classical
  have hle : ‖cutVec x B‖ ≤ 0 := by
    simpa [cutSet, Finset.mem_filter] using hB
  have hzero : ‖cutVec x B‖ = 0 := le_antisymm hle (norm_nonneg _)
  have hvec : cutVec x B = 0 := norm_eq_zero.1 hzero
  simpa using congrArg (fun v : ellOneReal ↦ v k) hvec

private lemma sum_cutSet_eq_sum_univ {n : ℕ} (x : Fin n → ellOneReal)
    (g : Finset (Fin n) → ℝ) (k : ℕ) :
    ∑ B : cutSet x, g B.val * cutVec x B.val k = ∑ B : Finset (Fin n), g B * cutVec x B k := by
  rw [Finset.sum_coe_sort (cutSet x) fun B ↦ g B * cutVec x B k]
  refine Finset.sum_subset (Finset.subset_univ _) fun B _ hBnot ↦ ?_
  rw [cutVec_eq_zero_of_notMem x hBnot k, mul_zero]

private lemma lp_sum_apply {β : Type*} [Fintype β] (f : β → ellOneReal) (k : ℕ) :
    (∑ b : β, f b) k = ∑ b : β, f b k := by
  classical
  induction (Finset.univ : Finset β) using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
      rw [Finset.sum_insert hbs, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert hbs]

/-- Exact reconstruction `T(z_i) = x_i` (Eq. (2.1), `main.tex:214`). -/
theorem cutMap_apply_cutIndicator {n : ℕ} (hn : 0 < n) (x : Fin n → ellOneReal) (i : Fin n) :
    cutMap hn x (cutIndicator x i) = x i := by
  ext k
  simp only [cutMap_apply, lp.coeFn_add, Pi.add_apply, lp_sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, cutBase_apply, cutIndicator]
  rw [sum_cutSet_eq_sum_univ x (fun B ↦ if i ∈ B then (1 : ℝ) else 0) k]
  exact (upper_cut_representation_one_dim hn fun j ↦ x j k).left i

/-- Weighted-`ℓ₁` cut distance identity `‖x_i - x_j‖₁ = ‖z_i - z_j‖_{1,w}`
(Eq. (2.2), `main.tex:215-216`). -/
theorem dist_eq_weightedL1Norm_cutIndicator {n : ℕ} (hn : 0 < n) (x : Fin n → ellOneReal)
    (i j : Fin n) :
    dist (x i) (x j) = weightedL1Norm (cutWeight x) (cutIndicator x i - cutIndicator x j) := by
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one, lp.coeFn_sub, Pi.sub_apply,
    Real.norm_eq_abs]
  have hpt : ∀ k : ℕ, |x i k - x j k| =
      ∑ B : cutSet x, |cutIndicator x i B - cutIndicator x j B| * cutVec x B.val k := by
    intro k
    have h1 := (upper_cut_representation_one_dim hn fun r ↦ x r k).right.left i j
    rw [h1]
    exact (sum_cutSet_eq_sum_univ x
      (fun B ↦ |(if i ∈ B then (1 : ℝ) else 0) - (if j ∈ B then (1 : ℝ) else 0)|) k).symm
  simp_rw [hpt]
  have hsumm : ∀ B ∈ (Finset.univ : Finset (cutSet x)),
      Summable fun k : ℕ ↦ |cutIndicator x i B - cutIndicator x j B| * cutVec x B.val k :=
    fun B _ ↦ (cutVec_summable x B.val).mul_left _
  rw [Summable.tsum_finsetSum hsumm]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [tsum_mul_left, ← norm_cutVec_eq_tsum, cutWeight, mul_comm]
  rfl

/-- Squared weighted-Hilbert cut distance identity `‖x_i - x_j‖₁ = ‖z_i - z_j‖_H²`
(Eq. (2.2), `main.tex:215-216`). -/
theorem dist_eq_weightedHilbertSq_cutIndicator {n : ℕ} (hn : 0 < n) (x : Fin n → ellOneReal)
    (i j : Fin n) :
    dist (x i) (x j) = weightedHilbertSq (cutWeight x) (cutIndicator x i - cutIndicator x j) := by
  rw [dist_eq_weightedL1Norm_cutIndicator hn x i j]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rcases cutIndicator_binary x i B with hi | hi <;>
    rcases cutIndicator_binary x j B with hj | hj <;>
    simp [Pi.sub_apply, hi, hj]

/-- Contractivity `‖T(u) - T(u')‖₁ ≤ ‖u - u'‖_{1,w}` (Eq. (2.3), `main.tex:218-219`). -/
theorem dist_cutMap_le_weightedL1Norm {n : ℕ} (hn : 0 < n) (x : Fin n → ellOneReal)
    (u u' : cutSet x → ℝ) :
    dist (cutMap hn x u) (cutMap hn x u') ≤ weightedL1Norm (cutWeight x) (u - u') := by
  rw [dist_eq_norm, cutMap_apply, cutMap_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  calc ‖∑ B : cutSet x, (u B • cutVec x B.val - u' B • cutVec x B.val)‖
      ≤ ∑ B : cutSet x, ‖u B • cutVec x B.val - u' B • cutVec x B.val‖ := norm_sum_le _ _
    _ = ∑ B : cutSet x, cutWeight x B * |u B - u' B| := by
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, cutWeight, mul_comm]

/-- Nonemptiness of the positive-weight cut family when the points `x_i` do not all coincide
(`main.tex:266-267`). -/
theorem cutSet_nonempty_of_not_const {n : ℕ} (hn : 0 < n) {x : Fin n → ellOneReal}
    (hnc : ¬ ∀ i j, x i = x j) : (cutSet x).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  refine hnc fun i j ↦ ?_
  ext k
  refine (upper_cut_representation_one_dim hn fun r ↦ x r k).right.right.right ?_ i j
  intro B
  exact cutVec_eq_zero_of_notMem x (by simp [hempty]) k

/-- Pointwise coordinate decomposition of the median of three vectors in terms of `cutBase` and
`cutVec` (Subsection 5.3, `main.tex:580-588`). -/
theorem realMedian_eq_cut_sum {n : ℕ} (hn : 0 < n) (x : Fin n → ellOneReal)
    (i₁ i₂ i₃ : Fin n) (k : ℕ) :
    realMedian (x i₁ k) (x i₂ k) (x i₃ k) =
      cutBase hn x k + ∑ B : cutSet x,
        (if 2 ≤ (if i₁ ∈ B.val then 1 else 0) + (if i₂ ∈ B.val then 1 else 0) +
            (if i₃ ∈ B.val then (1 : ℕ) else 0)
          then (1 : ℝ) else 0) * cutVec x B.val k := by
  rw [sum_cutSet_eq_sum_univ x
    (fun B ↦ if 2 ≤ (if i₁ ∈ B then 1 else 0) + (if i₂ ∈ B then 1 else 0) +
        (if i₃ ∈ B then (1 : ℕ) else 0) then (1 : ℝ) else 0) k]
  exact (upper_cut_representation_one_dim hn fun r ↦ x r k).right.right.left i₁ i₂ i₃

/-- **Lemma 2.1** (`main.tex:200-222`): Given `x₁, …, xₙ ∈ ℓ₁` (`n ≥ 1`), either all points
coincide, or there exist a finite nonempty cut set `ℬ`, strictly positive weights `w`, binary
vectors `z_i ∈ {0, 1}^ℬ`, and an affine map `T : (ℬ → ℝ) →ᵃ[ℝ] ℓ₁` satisfying Eqs. (2.1)–(2.3). -/
theorem exists_finite_cut_representation {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ellOneReal) :
    (∀ i j, x i = x j) ∨
      ∃ (ℬ : Type) (_ : Fintype ℬ) (_ : Nonempty ℬ) (w : ℬ → ℝ) (z : Fin n → ℬ → ℝ)
        (T : (ℬ → ℝ) →ᵃ[ℝ] ellOneReal),
        (∀ b, 0 < w b) ∧
        (∀ i b, z i b = 0 ∨ z i b = 1) ∧
        (∀ i, T (z i) = x i) ∧
        (∀ i j, dist (x i) (x j) = weightedL1Norm w (z i - z j) ∧
          weightedL1Norm w (z i - z j) = weightedHilbertSq w (z i - z j)) ∧
        (∀ u u', dist (T u) (T u') ≤ weightedL1Norm w (u - u')) := by
  by_cases hconst : ∀ i j, x i = x j
  · exact Or.inl hconst
  · have hn0 : 0 < n := hn
    have hne : Nonempty (cutSet x) := (cutSet_nonempty_of_not_const hn0 hconst).to_subtype
    refine Or.inr ⟨cutSet x, inferInstance, hne, cutWeight x, cutIndicator x, cutMap hn0 x,
      cutWeight_pos x, cutIndicator_binary x, cutMap_apply_cutIndicator hn0 x, ?_,
      dist_cutMap_le_weightedL1Norm hn0 x⟩
    intro i j
    refine ⟨dist_eq_weightedL1Norm_cutIndicator hn0 x i j, ?_⟩
    rw [← dist_eq_weightedL1Norm_cutIndicator hn0 x i j,
      dist_eq_weightedHilbertSq_cutIndicator hn0 x i j]

end

end Papers.openai_math_332_metric_markov_cotype

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chandra, "Some topological
   properties and bi-Lipschitz equivalence of graph-directed attractors", arXiv:2605.19097,
   https://arxiv.org/abs/2605.19097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19097.BiLipschitz

/-!
# Pairwise Bi-Lipschitz Equivalence of Component Attractors

Formalization of `main.tex` lines 566–605 of Subhash Chandra,
*Some topological properties and bi-Lipschitz equivalence of graph-directed attractors*
(`arXiv:2605.19097v2`).

## Main declarations

- `areBiLipschitzEquiv_union_of_selfSimilarBDP`: self-similarity gluing under bounded distortion
  ($A = L_0(A) \sqcup L_1(A) \sqcup C \implies A \simeq S_0(A) \sqcup B$).
- `areBiLipschitzEquiv_biUnion_of_selfSimilarBDP`: finite disjoint bi-Lipschitz copies
  $\bigsqcup_{k \in s} S_k(A)$ of a self-similar BDP set $A$ are bi-Lipschitz equivalent to $A$.
- `theorem_2_6`: for any strongly connected bi-Lipschitz GDIFS satisfying SSC and BDP, all
  component attractors $A_i$ and $A_j$ are pairwise bi-Lipschitz equivalent.
- `cantorPairGDIFS`, `cantorPairGDIFS_biLipschitzEquiv`: concrete two-vertex, four-edge Cantor-type
  GDIFS in $\mathbb{R}^1$ jointly inhabiting `IsStronglyConnected`, `IsBiLipschitzGDIFS`,
  `SatisfiesSSC`, and `SatisfiesBDP` with distinct multi-point component attractors.

## Source correspondence

- Theorem 2.7 (`main.tex` lines 566–605): `areBiLipschitzEquiv_union_of_selfSimilarBDP`,
  `areBiLipschitzEquiv_biUnion_of_selfSimilarBDP`, and `theorem_2_6`.

## Formalization Notes

None.
-/

public section

open Dynamics Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_19097

/-! ### Self-Similarity Gluing Under Bounded Distortion -/

private theorem real_le_max_toNNReal (x : ℝ) (a b : ℝ≥0) :
    x ≤ (max (max a b) (Real.toNNReal x) : ℝ≥0) := by
  by_cases hx : 0 ≤ x
  · exact (Real.coe_toNNReal x hx).symm.trans_le (NNReal.coe_le_coe.mpr (le_max_right _ _))
  · exact (le_of_not_ge hx).trans (NNReal.coe_nonneg _)

private theorem bdp_cross_bound {K D M α β a b : ℝ} (hK : 0 < K) (hD : 0 < D) (hM : 0 < M)
    (ha : a ≤ β * M) (hb : α * D ≤ b) (hbdp : β ≤ K * α) : a ≤ (K * M * D⁻¹) * b := by
  have hα : α ≤ D⁻¹ * b := (le_inv_mul_iff₀ hD).mpr (by linarith [mul_comm α D])
  calc a ≤ β * M := ha
    _ ≤ (K * α) * M := mul_le_mul_of_nonneg_right hbdp hM.le
    _ ≤ (K * (D⁻¹ * b)) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα hK.le) hM.le
    _ = (K * M * D⁻¹) * b := by ring

private theorem biLipschitzWith_iterate {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c₁ c₂ : ℝ≥0}
    (hf : BiLipschitzWith c₁ c₂ f) : ∀ k : ℕ, BiLipschitzWith (c₁ ^ k) (c₂ ^ k) (f^[k])
  | 0 => BiLipschitzWith.id
  | k + 1 => by
      rw [iterate_succ', pow_succ, pow_succ']; exact hf.comp (biLipschitzWith_iterate hf k)

private theorem isLipschitz_iterate {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : Metric.IsLipschitz f) :
    ∀ k : ℕ, Metric.IsLipschitz (f^[k])
  | 0 => Metric.isLipschitz_id
  | k + 1 => by rw [iterate_succ']; exact hf.comp (isLipschitz_iterate hf k)

private theorem lowerLipschitzConst_iterate_step {d : ℕ} [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a r : ℝ≥0}
    (ha : 0 < a) (hr : r < 1) (hf : BiLipschitzWith a r f) (n : ℕ) :
    Metric.lowerLipschitzConst (f^[n + 1]) ≤ Metric.lowerLipschitzConst (f^[n]) ∧
      Metric.lowerLipschitzConst (f^[n]) ≤
        max (a : ℝ) 1 * Metric.lowerLipschitzConst (f^[n + 1]) := by
  have ha_pos : 0 < (a : ℝ) := NNReal.coe_pos.mpr ha
  have hlo : (a : ℝ)⁻¹ * Metric.lowerLipschitzConst (f^[n]) ≤
      Metric.lowerLipschitzConst (f^[n + 1]) := by
    rw [iterate_succ']
    exact (mul_le_mul_of_nonneg_right (Metric.le_lowerLipschitzConst_of_forall fun p q ↦
        (inv_mul_le_iff₀ ha_pos).mpr (biLipschitzWith_iff_dist.mp hf p q).1)
      (Metric.lowerLipschitzConst_nonneg _)).trans (lowerLipschitzConst_mul_le_comp f _)
  exact ⟨Metric.le_lowerLipschitzConst_of_forall fun p q ↦ by
      rw [iterate_succ']
      exact (Metric.mul_dist_le_dist_of_lowerLipschitzConst (f ∘ f^[n]) p q).trans
        ((hf.2.dist_le_mul _ _).trans
          (mul_le_of_le_one_left dist_nonneg (NNReal.coe_le_coe.mpr hr.le))),
    by calc Metric.lowerLipschitzConst (f^[n])
          = (a : ℝ) * ((a : ℝ)⁻¹ * Metric.lowerLipschitzConst (f^[n])) := by
              field_simp [ha_pos.ne']
        _ ≤ max (a : ℝ) 1 * Metric.lowerLipschitzConst (f^[n + 1]) := mul_le_mul (le_max_left _ 1)
              hlo (mul_nonneg (inv_nonneg.mpr ha_pos.le) (Metric.lowerLipschitzConst_nonneg _))
              (le_max_of_le_right zero_le_one)⟩

private theorem selfSimilarBDP_remove_piece {d : ℕ} [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {A C : Set (EuclideanSpace ℝ (Fin d))}
    {L₀ L₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a₀ r₀ a₁ r₁ : ℝ≥0}
    (hL₀ : BiLipschitzWith a₀ r₀ L₀) (ha₁ : 0 < a₁) (hr₁ : r₁ < 1) (hL₁ : BiLipschitzWith a₁ r₁ L₁)
    (hA : IsCompact A) (hC : IsCompact C) (hA_ne : A.Nonempty)
    (hdecomp : A = L₀ '' A ∪ (L₁ '' A ∪ C)) (hdisj₀₁ : Disjoint (L₀ '' A) (L₁ '' A))
    (hdisj₀C : Disjoint (L₀ '' A) C) (hdisj₁C : Disjoint (L₁ '' A) C)
    (hbdp₁ : ∃ K' : ℝ, 0 < K' ∧ ∀ n : ℕ,
      Metric.lipschitzSeminorm (L₁^[n]) ≤ K' * Metric.lowerLipschitzConst (L₁^[n])) :
    AreBiLipschitzEquiv (L₁ '' A ∪ C) A := by
  classical
  have hcontr : ContractingWith r₁ L₁ := ⟨hr₁, hL₁.2⟩
  let t := hcontr.fixedPoint; have ht_fix : L₁ t = t := hcontr.fixedPoint_isFixedPt
  have hL₀s : L₀ '' A ⊆ A := subset_union_left.trans hdecomp.symm.subset
  have hL₁s : L₁ '' A ⊆ A := subset_union_left.trans (subset_union_right.trans hdecomp.symm.subset)
  have hCs : C ⊆ A := subset_union_right.trans (subset_union_right.trans hdecomp.symm.subset)
  have hL₁_it : ∀ k : ℕ, L₁^[k] '' A ⊆ A := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ', image_comp]; exact (image_mono ih).trans hL₁s
  have ht_mem : t ∈ A := let ⟨a₀', ha₀'⟩ := hA_ne; hA.isClosed.mem_of_tendsto
    (hcontr.tendsto_iterate_fixedPoint a₀') (Eventually.of_forall fun k ↦ hL₁_it k ⟨a₀', ha₀', rfl⟩)
  let W₀ := ⋃ m : ℕ, L₁^[m] '' (L₀ '' A); let C' := (⋃ m : ℕ, L₁^[m] '' C) ∪ {t}
  have hW₀s : W₀ ⊆ A := iUnion_subset fun m ↦ (image_mono hL₀s).trans (hL₁_it m)
  have hC's : C' ⊆ A := union_subset
    (iUnion_subset fun m ↦ (image_mono hCs).trans (hL₁_it m)) (singleton_subset_iff.mpr ht_mem)
  have hshift : ∀ (a b : ℕ) (z : EuclideanSpace ℝ (Fin d)), L₁^[a + b] z = L₁^[a] (L₁^[b] z) :=
    fun a b z ↦ by rw [← iterate_add_apply, add_comm a b]
  have hA_eq : A = W₀ ∪ C' := by
    refine Subset.antisymm (fun x hx ↦ ?_) (union_subset hW₀s hC's)
    by_cases hxt : x = t
    · exact Or.inr (Or.inr hxt)
    · have hex : ∃ N : ℕ, x ∉ L₁^[N] '' A := by
        by_contra hall; push Not at hall
        have hlim : Tendsto (fun N : ℕ ↦ (r₁ : ℝ) ^ N * Metric.diam A) atTop (𝓝 0) := by
          simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one r₁.coe_nonneg
            (NNReal.coe_lt_coe.mpr hr₁)).mul_const (Metric.diam A)
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 _ (dist_pos.mpr hxt))
        obtain ⟨y, hy, rfl⟩ := hall N
        have hd : dist (L₁^[N] y) t ≤ (r₁ : ℝ) ^ N * Metric.diam A := by
          rw [← IsFixedPt.iterate ht_fix N]
          exact ((biLipschitzWith_iterate hL₁ N).2.dist_le_mul y t).trans (mul_le_mul_of_nonneg_left
            (Metric.dist_le_diam_of_mem hA.isBounded hy ht_mem) (by positivity))
        linarith [hN N le_rfl]
      cases hN : Nat.find hex with
      | zero => exact False.elim ((hN ▸ Nat.find_spec hex) (by simpa using hx))
      | succ M =>
          obtain ⟨z, hz, rfl⟩ : x ∈ L₁^[M] '' A := by
            by_contra hnot; exact Nat.find_min hex (by omega : M < Nat.find hex) hnot
          rw [hdecomp] at hz; rcases hz with hz₀ | hz₁ | hzC
          · exact Or.inl (mem_iUnion.mpr ⟨M, ⟨z, hz₀, rfl⟩⟩)
          · exact False.elim ((hN ▸ Nat.find_spec hex)
              (by rw [iterate_succ, image_comp]; exact ⟨z, hz₁, rfl⟩))
          · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨M, ⟨z, hzC, rfl⟩⟩))
  have hdisj_WC' : Disjoint W₀ C' := by
    rw [disjoint_left]; rintro x hxW hxC; obtain ⟨idx, y₀, hy₀, rfl⟩ := mem_iUnion.mp hxW
    rcases hxC with hxC_u | hxt
    · obtain ⟨m, c, hc, hpm⟩ := mem_iUnion.mp hxC_u
      rcases lt_trichotomy idx m with hlt | rfl | hgt
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt; rw [add_assoc, hshift] at hpm
        have h1 := (biLipschitzWith_iterate hL₁ idx).injective hpm; rw [iterate_succ_apply'] at h1
        exact disjoint_left.mp hdisj₀₁ hy₀ ⟨L₁^[k] c, hL₁_it k ⟨c, hCs hc, rfl⟩, h1⟩
      · exact disjoint_left.mp hdisj₀C hy₀ (((biLipschitzWith_iterate hL₁ idx).injective hpm) ▸ hc)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt; rw [add_assoc, hshift] at hpm
        have h1 := (biLipschitzWith_iterate hL₁ m).injective hpm; rw [iterate_succ_apply'] at h1
        exact disjoint_left.mp hdisj₁C ⟨L₁^[k] y₀, hL₁_it k ⟨y₀, hL₀s hy₀, rfl⟩, h1.symm⟩ hc
    · exact disjoint_left.mp hdisj₀₁ (((biLipschitzWith_iterate hL₁ idx).injective
        (hxt.trans (IsFixedPt.iterate ht_fix idx).symm)) ▸ hy₀) ⟨t, ht_mem, ht_fix⟩
  let θ := fun x ↦ if x ∈ W₀ then L₁ x else x
  have hθ_img : θ '' A = L₁ '' A ∪ C := by
    ext y; simp only [mem_image, mem_union, θ]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩; rw [hA_eq] at hx; rcases hx with hxW | hxC
      · simp only [hxW, ↓reduceIte]; exact Or.inl ⟨x, hW₀s hxW, rfl⟩
      · have hxN : x ∉ W₀ := fun h ↦ disjoint_left.mp hdisj_WC' h hxC
        simp only [hxN, ↓reduceIte]; rcases hxC with hxCu | rfl
        · obtain ⟨_ | m, c, hc, rfl⟩ := mem_iUnion.mp hxCu
          · exact Or.inr hc
          · exact Or.inl ⟨L₁^[m] c, hL₁_it m ⟨c, hCs hc, rfl⟩, (iterate_succ_apply' L₁ m c).symm⟩
        · exact Or.inl ⟨t, ht_mem, ht_fix⟩
    · rintro (⟨x, hx, rfl⟩ | hyC)
      · rw [hA_eq] at hx; rcases hx with hxW | hxC
        · exact ⟨x, hW₀s hxW, by simp only [hxW, ↓reduceIte]⟩
        · have hyC' : L₁ x ∈ C' := by
            rcases hxC with hxCu | rfl
            · obtain ⟨m, c, hc, rfl⟩ := mem_iUnion.mp hxCu
              exact Or.inl (mem_iUnion.mpr ⟨m + 1, c, hc, iterate_succ_apply' L₁ m c⟩)
            · exact Or.inr ht_fix
          have hN : L₁ x ∉ W₀ := fun h ↦ disjoint_left.mp hdisj_WC' h hyC'
          exact ⟨L₁ x, hC's hyC', by simp only [hN, ↓reduceIte]⟩
      · have hyC' : y ∈ C' := Or.inl (mem_iUnion.mpr ⟨0, y, hyC, rfl⟩)
        have hN : y ∉ W₀ := fun h ↦ disjoint_left.mp hdisj_WC' h hyC'
        exact ⟨y, hC's hyC', by simp only [hN, ↓reduceIte]⟩
  obtain ⟨K', hK'_pos, hK'⟩ := hbdp₁
  let D := min (compactPairSep (L₀ '' A) (L₁ '' A))
    (min (compactPairSep (L₀ '' A) C) (compactPairSep (L₁ '' A) C))
  have hD_pos : 0 < D :=
    lt_min (compactPairSep_pos _ _) (lt_min (compactPairSep_pos _ _) (compactPairSep_pos _ _))
  let SepPair (u v : EuclideanSpace ℝ (Fin d)) : Prop := u ∈ A ∧ v ∈ A ∧ D ≤ dist u v
  have hsep01 : ∀ u ∈ L₀ '' A, ∀ v ∈ L₁ '' A, SepPair u v := fun u hu v hv ↦
    ⟨hL₀s hu, hL₁s hv, (min_le_left _ _).trans
      (compactPairSep_le (hA.image hL₀.continuous) (hA.image hL₁.continuous) hdisj₀₁ hu hv)⟩
  have hsep0C : ∀ u ∈ L₀ '' A, ∀ v ∈ C, SepPair u v := fun u hu v hv ↦
    ⟨hL₀s hu, hCs hv, (min_le_right _ _).trans ((min_le_left _ _).trans
      (compactPairSep_le (hA.image hL₀.continuous) hC hdisj₀C hu hv))⟩
  have hsep1C : ∀ u ∈ L₁ '' A, ∀ v ∈ C, SepPair u v := fun u hu v hv ↦
    ⟨hL₁s hu, hCs hv, (min_le_right _ _).trans ((min_le_right _ _).trans
      (compactPairSep_le (hA.image hL₁.continuous) hC hdisj₁C hu hv))⟩
  let MA := max (Metric.diam A) 1; have hMA_pos : 0 < MA := zero_lt_one.trans_le (le_max_right _ 1)
  let Bconst := K' * max (a₁ : ℝ) 1 * MA * D⁻¹
  let C₁ : ℝ≥0 := max (max a₁ 1) (Real.toNNReal Bconst)
  let C₂ : ℝ≥0 := max (max r₁ 1) (Real.toNNReal Bconst)
  have hcross_WC : ∀ x ∈ W₀, ∀ y ∈ C',
      dist x y ≤ C₁ * dist (θ x) (θ y) ∧ dist (θ x) (θ y) ≤ C₂ * dist x y := by
    intro x hxW y hyC; have hyN : y ∉ W₀ := fun h ↦ disjoint_left.mp hdisj_WC' h hyC
    simp only [θ, hxW, hyN, ↓reduceIte]; obtain ⟨idx, y₀, hy₀, rfl⟩ := mem_iUnion.mp hxW
    have hex_pairs : ∃ (k k' : ℕ) (u v u' v' : EuclideanSpace ℝ (Fin d)),
        (k' = k ∨ k' = k + 1) ∧ L₁^[idx] y₀ = L₁^[k] u ∧ y = L₁^[k] v ∧
        L₁ (L₁^[idx] y₀) = L₁^[k'] u' ∧ y = L₁^[k'] v' ∧ SepPair u v ∧ SepPair u' v' := by
      rcases hyC with hyC_u | rfl
      · obtain ⟨m, c, hc, rfl⟩ := mem_iUnion.mp hyC_u
        rcases lt_trichotomy idx m with hlt | rfl | hgt
        · obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_lt hlt
          have hiterC : ∀ n, L₁^[n + 1] c ∈ L₁ '' A := fun n ↦ by
            rw [iterate_succ']; exact ⟨L₁^[n] c, hL₁_it n ⟨c, hCs hc, rfl⟩, rfl⟩
          refine ⟨idx, idx + 1, y₀, L₁^[d' + 1] c, y₀, L₁^[d'] c, Or.inr rfl, rfl,
            hshift idx (d' + 1) c, (iterate_succ_apply' L₁ idx y₀).symm,
            by rw [show idx + d' + 1 = (idx + 1) + d' by omega, hshift],
            hsep01 y₀ hy₀ _ (hiterC d'), ?_⟩
          cases d' with
          | zero => exact hsep0C y₀ hy₀ c hc
          | succ d' => exact hsep01 y₀ hy₀ _ (hiterC d')
        · exact ⟨idx, idx, y₀, c, L₁ y₀, c, Or.inl rfl, rfl, rfl,
            (iterate_succ_apply' L₁ idx y₀).symm.trans (iterate_succ_apply L₁ idx y₀), rfl,
            hsep0C y₀ hy₀ c hc, hsep1C (L₁ y₀) ⟨y₀, hL₀s hy₀, rfl⟩ c hc⟩
        · obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_lt hgt
          have hiterY : ∀ n, L₁^[n + 1] y₀ ∈ L₁ '' A := fun n ↦ by
            rw [iterate_succ']; exact ⟨L₁^[n] y₀, hL₁_it n ⟨y₀, hL₀s hy₀, rfl⟩, rfl⟩
          have hs2 : (m + d' + 1).succ = m + (d' + 2) := by omega
          exact ⟨m, m, L₁^[d' + 1] y₀, c, L₁^[d' + 2] y₀, c, Or.inl rfl, hshift m (d' + 1) y₀, rfl,
            by rw [← iterate_succ_apply' L₁, hs2, hshift], rfl,
            hsep1C _ (hiterY d') c hc, hsep1C _ (hiterY (d' + 1)) c hc⟩
      · exact ⟨idx, idx + 1, y₀, t, y₀, t, Or.inr rfl, rfl, (IsFixedPt.iterate ht_fix idx).symm,
          (iterate_succ_apply' L₁ idx y₀).symm, (IsFixedPt.iterate ht_fix (idx + 1)).symm,
          hsep01 y₀ hy₀ t ⟨t, ht_mem, ht_fix⟩, hsep01 y₀ hy₀ t ⟨t, ht_mem, ht_fix⟩⟩
    obtain ⟨k, k', u, v, u', v', hkk', hx_eq, hy_eq, hθx_eq, hθy_eq,
      ⟨huA, hvA, hD1⟩, ⟨hu'A, hv'A, hD2⟩⟩ := hex_pairs
    have hα : Metric.lowerLipschitzConst (L₁^[k']) ≤
          max (a₁ : ℝ) 1 * Metric.lowerLipschitzConst (L₁^[k]) ∧
        Metric.lowerLipschitzConst (L₁^[k]) ≤
          max (a₁ : ℝ) 1 * Metric.lowerLipschitzConst (L₁^[k']) := by
      rcases hkk' with rfl | rfl
      · exact ⟨le_mul_of_one_le_left (Metric.lowerLipschitzConst_nonneg _) (le_max_right _ 1),
          le_mul_of_one_le_left (Metric.lowerLipschitzConst_nonneg _) (le_max_right _ 1)⟩
      · obtain ⟨hs1, hs2⟩ := lowerLipschitzConst_iterate_step ha₁ hr₁ hL₁ k
        exact ⟨hs1.trans (le_mul_of_one_le_left (Metric.lowerLipschitzConst_nonneg _)
          (le_max_right _ 1)), hs2⟩
    have hbd : ∀ (n : ℕ) (p q : EuclideanSpace ℝ (Fin d)), p ∈ A → q ∈ A → D ≤ dist p q →
        Metric.lowerLipschitzConst (L₁^[n]) * D ≤ dist (L₁^[n] p) (L₁^[n] q) ∧
        dist (L₁^[n] p) (L₁^[n] q) ≤ Metric.lipschitzSeminorm (L₁^[n]) * MA :=
      fun n p q hp hq hDpq ↦
        ⟨(mul_le_mul_of_nonneg_left hDpq (Metric.lowerLipschitzConst_nonneg _)).trans
            (Metric.mul_dist_le_dist_of_lowerLipschitzConst (L₁^[n]) p q),
         (Metric.dist_le_lipschitzSeminorm_mul_dist (isLipschitz_iterate hL₁.2.isLipschitz n) p q)
            |>.trans (mul_le_mul_of_nonneg_left ((Metric.dist_le_diam_of_mem hA.isBounded hp hq)
              |>.trans (le_max_left _ 1)) (Metric.lipschitzSeminorm_nonneg _))⟩
    obtain ⟨hdx_lo, hdx_hi⟩ := hx_eq ▸ hy_eq ▸ hbd k u v huA hvA hD1
    obtain ⟨hθ_lo, hθ_hi⟩ := hθx_eq ▸ hθy_eq ▸ hbd k' u' v' hu'A hv'A hD2
    exact ⟨(bdp_cross_bound (by positivity) hD_pos hMA_pos hdx_hi hθ_lo ((hK' k).trans
        ((mul_le_mul_of_nonneg_left hα.2 hK'_pos.le).trans_eq (mul_assoc _ _ _).symm))).trans
        (mul_le_mul_of_nonneg_right (real_le_max_toNNReal _ _ _) dist_nonneg),
      (bdp_cross_bound (by positivity) hD_pos hMA_pos hθ_hi hdx_lo ((hK' k').trans
        ((mul_le_mul_of_nonneg_left hα.1 hK'_pos.le).trans_eq (mul_assoc _ _ _).symm))).trans
        (mul_le_mul_of_nonneg_right (real_le_max_toNNReal _ _ _) dist_nonneg)⟩
  have hθ_bi : BiLipschitzOnWith C₁ C₂ θ A := by
    refine biLipschitzOnWith_iff_dist.mpr fun x hx y hy ↦ ?_
    rw [hA_eq] at hx hy; rcases hx with hxW | hxC <;> rcases hy with hyW | hyC
    · simp only [θ, hxW, hyW, ↓reduceIte]
      exact biLipschitzWith_iff_dist.mp (hL₁.mono ((le_max_left a₁ 1).trans (le_max_left _ _))
        ((le_max_left r₁ 1).trans (le_max_left _ _))) x y
    · exact hcross_WC x hxW y hyC
    · rw [dist_comm x y, dist_comm (θ x) (θ y)]; exact hcross_WC y hyW x hxC
    · have hxN : x ∉ W₀ := fun h ↦ disjoint_left.mp hdisj_WC' h hxC
      have hyN : y ∉ W₀ := fun h ↦ disjoint_left.mp hdisj_WC' h hyC
      simp only [θ, hxN, hyN, ↓reduceIte]
      exact ⟨le_mul_of_one_le_left dist_nonneg
          (NNReal.coe_le_coe.mpr ((le_max_right a₁ 1).trans (le_max_left _ _))),
        le_mul_of_one_le_left dist_nonneg
          (NNReal.coe_le_coe.mpr ((le_max_right r₁ 1).trans (le_max_left _ _)))⟩
  exact (hθ_img ▸ AreBiLipschitzEquiv.image_of_biLipschitzOnWith
    (ha₁.trans_le ((le_max_left a₁ 1).trans (le_max_left _ _))) hθ_bi).symm

/-- Self-similarity gluing under bounded distortion: if a compact set decomposes into pairwise
disjoint pieces $A = L_0(A) \sqcup L_1(A) \sqcup C$ with $L_0, L_1$ bi-Lipschitz, $L_1$ strictly
contractive and satisfying bounded distortion along its iterates, and $B \subseteq \mathbb{R}^d$
is a compact set disjoint from $S_0(A)$ and bi-Lipschitz equivalent to $A$, then $A$ is
bi-Lipschitz equivalent to $S_0(A) \cup B$. -/
theorem areBiLipschitzEquiv_union_of_selfSimilarBDP {d : ℕ}
    {A C B : Set (EuclideanSpace ℝ (Fin d))}
    {L₀ L₁ S₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a₀ r₀ a₁ r₁ b₀ s₀ : ℝ≥0}
    (ha₀ : 0 < a₀) (hL₀ : BiLipschitzWith a₀ r₀ L₀)
    (ha₁ : 0 < a₁) (hr₁ : r₁ < 1) (hL₁ : BiLipschitzWith a₁ r₁ L₁)
    (hb₀ : 0 < b₀) (hS₀ : BiLipschitzWith b₀ s₀ S₀) (hA : IsCompact A) (hC : IsCompact C)
    (hB : IsCompact B) (hdecomp : A = L₀ '' A ∪ (L₁ '' A ∪ C))
    (hdisj₀₁ : Disjoint (L₀ '' A) (L₁ '' A)) (hdisj₀C : Disjoint (L₀ '' A) C)
    (hdisj₁C : Disjoint (L₁ '' A) C)
    (hbdp₁ : ∃ K' : ℝ, 0 < K' ∧ ∀ n : ℕ,
      Metric.lipschitzSeminorm (L₁^[n]) ≤ K' * Metric.lowerLipschitzConst (L₁^[n]))
    (hdisj_SB : Disjoint (S₀ '' A) B) (hAB : AreBiLipschitzEquiv A B) :
    AreBiLipschitzEquiv A (S₀ '' A ∪ B) := by
  by_cases hd : 1 ≤ d
  · have hnt := nontrivial_euclideanSpace_of_one_le hd
    have hmain : AreBiLipschitzEquiv (L₁ '' A ∪ C) A := by
      by_cases hA_ne : A.Nonempty
      · exact selfSimilarBDP_remove_piece hL₀ ha₁ hr₁ hL₁ hA hC hA_ne hdecomp
          hdisj₀₁ hdisj₀C hdisj₁C hbdp₁
      · have hA_eq := Set.not_nonempty_iff_eq_empty.mp hA_ne
        have hC_eq : C = ∅ := by simpa [hA_eq] using hdecomp.symm
        rw [hA_eq, hC_eq, image_empty, union_empty]; exact AreBiLipschitzEquiv.refl ∅
    conv_lhs => rw [hdecomp]
    exact AreBiLipschitzEquiv.union_of_isCompact_disjoint
      (hA.image hL₀.continuous) ((hA.image hL₁.continuous).union hC)
      (Disjoint.union_right hdisj₀₁ hdisj₀C) (hA.image hS₀.continuous) hB hdisj_SB
      ((AreBiLipschitzEquiv.image_of_biLipschitzWith A ha₀ hL₀).symm.trans
        (AreBiLipschitzEquiv.image_of_biLipschitzWith A hb₀ hS₀)) (hmain.trans hAB)
  · obtain rfl : d = 0 := by omega
    have hsub0 : ∀ U : Set (EuclideanSpace ℝ (Fin 0)), U.Subsingleton := fun _ _ _ _ _ ↦
      (WithLp.equiv 2 (Fin 0 → ℝ)).injective (Subsingleton.elim _ _)
    by_cases hA_ne : A.Nonempty
    · obtain ⟨a, ha⟩ := hA_ne
      exact AreBiLipschitzEquiv.of_nonempty_subsingleton ⟨a, ha⟩ (hsub0 A)
        ⟨S₀ a, Or.inl ⟨a, ha, rfl⟩⟩ (hsub0 _)
    · have hB_eq : B = ∅ := Set.not_nonempty_iff_eq_empty.mp (hAB.nonempty_iff.not.mp hA_ne)
      rw [Set.not_nonempty_iff_eq_empty.mp hA_ne, hB_eq, image_empty, union_empty]
      exact AreBiLipschitzEquiv.refl ∅

/-- Any nonempty finite pairwise-disjoint union $\bigcup_{k \in s} S_k(A)$ of bi-Lipschitz images
of a compact self-similar BDP set $A$ is bi-Lipschitz equivalent to $A$. -/
theorem areBiLipschitzEquiv_biUnion_of_selfSimilarBDP {ι : Type*} {d : ℕ}
    {A C : Set (EuclideanSpace ℝ (Fin d))}
    {L₀ L₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a₀ r₀ a₁ r₁ : ℝ≥0}
    (ha₀ : 0 < a₀) (hL₀ : BiLipschitzWith a₀ r₀ L₀)
    (ha₁ : 0 < a₁) (hr₁ : r₁ < 1) (hL₁ : BiLipschitzWith a₁ r₁ L₁)
    (hA : IsCompact A) (hC : IsCompact C) (hdecomp : A = L₀ '' A ∪ (L₁ '' A ∪ C))
    (hdisj₀₁ : Disjoint (L₀ '' A) (L₁ '' A)) (hdisj₀C : Disjoint (L₀ '' A) C)
    (hdisj₁C : Disjoint (L₁ '' A) C)
    (hbdp₁ : ∃ K' : ℝ, 0 < K' ∧ ∀ n : ℕ,
      Metric.lipschitzSeminorm (L₁^[n]) ≤ K' * Metric.lowerLipschitzConst (L₁^[n]))
    (s : Finset ι) (hs : s.Nonempty)
    {S : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hS_bi : ∀ k ∈ s, ∃ b₀ s₀ : ℝ≥0, 0 < b₀ ∧ BiLipschitzWith b₀ s₀ (S k))
    (hS_disj : (s : Set ι).PairwiseDisjoint (fun k ↦ S k '' A)) :
    AreBiLipschitzEquiv A (⋃ k ∈ s, S k '' A) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k₀ =>
      obtain ⟨b₀, s₀, hb₀, hS₀⟩ := hS_bi k₀ (Finset.mem_singleton_self k₀)
      simpa using AreBiLipschitzEquiv.image_of_biLipschitzWith A hb₀ hS₀
  | cons k₀ s' hk₀ _ ih =>
      rw [Finset.cons_eq_insert, Finset.set_biUnion_insert]
      obtain ⟨b₀, s₀, hb₀, hS₀⟩ := hS_bi k₀ (Finset.mem_cons_self k₀ s')
      have hs_sub := Finset.subset_cons hk₀
      exact areBiLipschitzEquiv_union_of_selfSimilarBDP ha₀ hL₀ ha₁ hr₁ hL₁ hb₀ hS₀ hA hC
        (s'.isCompact_biUnion fun k hk ↦
          let ⟨_, _, _, hSk⟩ := hS_bi k (hs_sub hk); hA.image hSk.continuous)
        hdecomp hdisj₀₁ hdisj₀C hdisj₁C hbdp₁
        (Set.disjoint_iUnion₂_right.mpr fun k hk ↦
          hS_disj (Finset.mem_cons_self k₀ s') (hs_sub hk) (fun h ↦ hk₀ (h ▸ hk)))
        (ih (fun k hk ↦ hS_bi k (hs_sub hk)) (hS_disj.subset hs_sub))

/-! ### Prefix-Free Cutsets and Equivalence of All Component Attractors -/

section PrefixFreeCutsets
variable {V Gamma : Type*} [Fintype V] [DecidableEq V] [Fintype Gamma] [DecidableEq Gamma]
  {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)

private structure IsCutset (i : V) (W : Finset (List Gamma)) : Prop where
  adm : ∀ w ∈ W, IsAdmissibleGDFrom 𝒢.I 𝒢.T i w
  pfree : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ¬ (u <+: v)
  cover : 𝒢.attractor i = ⋃ w ∈ W, gdCell 𝒢.T 𝒢.S 𝒢.attractor i w

private theorem disjoint_gdCell_of_not_prefix
    (hssc : 𝒢.SatisfiesSSC) (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e)) :
    ∀ {i : V} {u v : List Gamma},
      IsAdmissibleGDFrom 𝒢.I 𝒢.T i u → IsAdmissibleGDFrom 𝒢.I 𝒢.T i v →
      ¬ (u <+: v) → ¬ (v <+: u) →
      Disjoint (gdCell 𝒢.T 𝒢.S 𝒢.attractor i u) (gdCell 𝒢.T 𝒢.S 𝒢.attractor i v)
  | _, [], _, _, _, huv, _ => False.elim (huv List.nil_prefix)
  | _, _ :: _, [], _, _, _, hvu => False.elim (hvu List.nil_prefix)
  | i, e :: u, e' :: v, hu, hv, huv, hvu => by
      rw [gdCell_cons, gdCell_cons]; by_cases hee' : e = e'
      · subst hee'; exact Set.disjoint_image_of_injective (hinj e)
          (disjoint_gdCell_of_not_prefix hssc hinj hu.2 hv.2
            (fun h ↦ huv (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
            (fun h ↦ hvu (List.cons_prefix_cons.mpr ⟨rfl, h⟩)))
      · exact (hssc i e e' hu.1 hv.1 hee').mono (image_mono (𝒢.gdCell_subset_attractor hu.2))
          (image_mono (𝒢.gdCell_subset_attractor hv.2))

private theorem isCutset_singleton_nil (i : V) : IsCutset 𝒢 i {[]} where
  adm w hw := by rw [Finset.mem_singleton] at hw; subst hw; trivial
  pfree u hu v hv huv := by
    rw [Finset.mem_singleton] at hu hv; exact False.elim (huv (hu.trans hv.symm))
  cover := by simp

private noncomputable def splitLeaf (i : V) (W : Finset (List Gamma)) (w₀ : List Gamma) :
    Finset (List Gamma) :=
  W.erase w₀ ∪ (gdEdgesFromFinset 𝒢.I (gdPathTerm 𝒢.T i w₀)).image (fun η ↦ w₀ ++ [η])

private theorem isCutset_splitLeaf {i : V} {W : Finset (List Gamma)}
    (hW : IsCutset 𝒢 i W) {w₀ : List Gamma} (hw₀ : w₀ ∈ W) :
    IsCutset 𝒢 i (splitLeaf 𝒢 i W w₀) ∧ (∀ w ∈ W, w ≠ w₀ → w ∈ splitLeaf 𝒢 i W w₀) ∧
      (∀ η : Gamma, 𝒢.I η = gdPathTerm 𝒢.T i w₀ → w₀ ++ [η] ∈ splitLeaf 𝒢 i W w₀) := by
  classical
  let E₀ := gdEdgesFromFinset 𝒢.I (gdPathTerm 𝒢.T i w₀)
  refine ⟨⟨?_, ?_, ?_⟩, fun w hw hne ↦ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hw⟩),
    fun η hη ↦ Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨η, mem_gdEdgesFromFinset_iff.mpr hη, rfl⟩)⟩
  · intro w hw; rcases Finset.mem_union.mp hw with hwE | hwN
    · exact hW.adm w (Finset.mem_of_mem_erase hwE)
    · obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hwN
      exact isAdmissibleGDFrom_concat.mpr ⟨hW.adm w₀ hw₀, mem_gdEdgesFromFinset_iff.mp hη⟩
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with huE | huN <;> rcases Finset.mem_union.mp hv with hvE | hvN
    · exact hW.pfree u (Finset.mem_of_mem_erase huE) v (Finset.mem_of_mem_erase hvE) huv
    · obtain ⟨η, -, rfl⟩ := Finset.mem_image.mp hvN; rintro ⟨_ | ⟨a, t⟩, ht⟩
      · exact huv (by simpa using ht)
      · have hdl := congrArg List.dropLast ht
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil a t), List.dropLast_concat] at hdl
        exact hW.pfree u (Finset.mem_of_mem_erase huE) w₀ hw₀ (Finset.ne_of_mem_erase huE) ⟨_, hdl⟩
    · obtain ⟨η, -, rfl⟩ := Finset.mem_image.mp huN; intro hpre
      exact hW.pfree w₀ hw₀ v (Finset.mem_of_mem_erase hvE) (Finset.ne_of_mem_erase hvE).symm
        (List.IsPrefix.trans ⟨[η], rfl⟩ hpre)
    · obtain ⟨η₁, -, rfl⟩ := Finset.mem_image.mp huN
      obtain ⟨η₂, -, rfl⟩ := Finset.mem_image.mp hvN; rintro ⟨_ | ⟨a, t⟩, ht⟩
      · exact huv (by simpa using ht)
      · have := congrArg List.length ht; simp at this
  · have hcell : gdCell 𝒢.T 𝒢.S 𝒢.attractor i w₀ =
        ⋃ w ∈ E₀.image (fun η ↦ w₀ ++ [η]), gdCell 𝒢.T 𝒢.S 𝒢.attractor i w := by
      rw [gdCell_def, 𝒢.attractor_eq_biUnion_edgesFrom (gdPathTerm 𝒢.T i w₀)]
      ext x; simp only [mem_image, mem_iUnion, Finset.mem_image, mem_gdEdgesFrom_iff,
        mem_gdEdgesFromFinset_iff, gdCell_def, E₀]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨η, hη, y, hy, rfl⟩, rfl⟩
        exact ⟨w₀ ++ [η], ⟨η, hη, rfl⟩, y, by simpa [gdPathTerm_concat] using hy,
          by simp [gdWordMap_append]⟩
      · rintro ⟨_, ⟨η, hη, rfl⟩, y, hy, rfl⟩
        exact ⟨𝒢.S η y, ⟨η, hη, y, by simpa [gdPathTerm_concat] using hy, rfl⟩,
          by simp [gdWordMap_append]⟩
    conv_lhs => rw [hW.cover, ← Finset.insert_erase hw₀, Finset.set_biUnion_insert, hcell]
    rw [splitLeaf, Finset.set_biUnion_union, union_comm]

private theorem exists_cutset_extendLeafAlong :
    ∀ (p : List Gamma) {i : V} {W : Finset (List Gamma)}, IsCutset 𝒢 i W →
      ∀ {w₀ : List Gamma}, w₀ ∈ W → IsAdmissibleGDFrom 𝒢.I 𝒢.T (gdPathTerm 𝒢.T i w₀) p →
      ∃ W' : Finset (List Gamma), IsCutset 𝒢 i W' ∧ w₀ ++ p ∈ W' ∧ (∀ w ∈ W, w ≠ w₀ → w ∈ W')
  | [], _, W, hW, w₀, hw₀, _ => ⟨W, hW, by simpa using hw₀, fun _ hw _ ↦ hw⟩
  | η :: q, i, W, hW, w₀, hw₀, hp => by
      obtain ⟨hW₁, hpres₁, hnew₁⟩ := isCutset_splitLeaf 𝒢 hW hw₀
      obtain ⟨W', hW', hw', hpres'⟩ := exists_cutset_extendLeafAlong q hW₁ (hnew₁ η hp.1)
        (by simpa [gdPathTerm_concat] using hp.2)
      exact ⟨W', hW', by simpa [List.append_assoc] using hw', fun w hw hne ↦
        hpres' w (hpres₁ w hw hne) fun hweq ↦ hW.pfree w₀ hw₀ w hw hne.symm ⟨[η], hweq.symm⟩⟩

private theorem exists_cutset_splitBranch (hconn : IsStronglyConnected 𝒢.I 𝒢.T)
    {v₀ : V} {e₀ e₁ : Gamma} (he₀ : e₀ ∈ gdEdgesFrom 𝒢.I v₀) (he₁ : e₁ ∈ gdEdgesFrom 𝒢.I v₀)
    (hee : e₀ ≠ e₁) {k : V} {W : Finset (List Gamma)} (hW : IsCutset 𝒢 k W)
    {u : List Gamma} (huW : u ∈ W) (m₀ : V) :
    ∃ (W' : Finset (List Gamma)) (r_new b_leaf : List Gamma),
      IsCutset 𝒢 k W' ∧ r_new ∈ W' ∧ b_leaf ∈ W' ∧ r_new ≠ b_leaf ∧ r_new ≠ [] ∧ b_leaf ≠ [] ∧
      u <+: r_new ∧ u <+: b_leaf ∧ gdPathTerm 𝒢.T k r_new = m₀ ∧ (∀ w ∈ W, w ≠ u → w ∈ W') := by
  obtain ⟨p₀, -, hp₀_adm, hp₀_term⟩ := hconn (gdPathTerm 𝒢.T k u) v₀
  obtain ⟨W₁, hW₁, hu₁_mem, hpres₁⟩ := exists_cutset_extendLeafAlong 𝒢 p₀ hW huW hp₀_adm
  have hu₁_term : gdPathTerm 𝒢.T k (u ++ p₀) = v₀ := by rw [gdPathTerm_append, hp₀_term]
  obtain ⟨hW₂, hpres₂, hnew₂⟩ := isCutset_splitLeaf 𝒢 hW₁ hu₁_mem
  have hab_ne : (u ++ p₀) ++ [e₀] ≠ (u ++ p₀) ++ [e₁] := fun h ↦
    hee (List.cons_eq_cons.mp ((List.append_right_inj _).mp h)).1
  obtain ⟨q₀, -, hq₀_adm, hq₀_term⟩ := hconn (𝒢.T e₀) m₀
  obtain ⟨W₃, hW₃, hr_mem, hpres₃⟩ := exists_cutset_extendLeafAlong 𝒢 q₀ hW₂
    (hnew₂ e₀ (he₀.trans hu₁_term.symm)) (by simpa [gdPathTerm_concat] using hq₀_adm)
  exact ⟨W₃, ((u ++ p₀) ++ [e₀]) ++ q₀, (u ++ p₀) ++ [e₁], hW₃, hr_mem,
    hpres₃ _ (hnew₂ e₁ (he₁.trans hu₁_term.symm)) hab_ne.symm,
    (fun h ↦ hee (by simpa [List.append_assoc] using congrArg (fun l ↦ l[(u ++ p₀).length]?) h)),
    by simp, by simp, ⟨(p₀ ++ [e₀]) ++ q₀, by simp [List.append_assoc]⟩,
    ⟨p₀ ++ [e₁], by simp [List.append_assoc]⟩, by simp [gdPathTerm_append, hq₀_term],
    fun w hw hne ↦ hpres₃ w (hpres₂ w (hpres₁ w hw hne) fun h ↦
      hW.pfree u huW w hw hne.symm ⟨p₀, h.symm⟩) fun h ↦
      hW.pfree u huW w hw hne.symm ⟨p₀ ++ [e₀], by rw [← List.append_assoc, ← h]⟩⟩

private def repeatWord {Gamma : Type*} (w : List Gamma) : ℕ → List Gamma
  | 0 => []
  | k + 1 => w ++ repeatWord w k

private theorem repeatWord_spec {V Gamma X : Type*} (I T : Gamma → V) (S : Gamma → X → X)
    {i : V} {w : List Gamma} (hw_adm : IsAdmissibleGDFrom I T i w)
    (hw_term : gdPathTerm T i w = i) :
    ∀ k : ℕ, repeatWord w k ∈ gdWordsBetween I T i i ∧
      gdWordMap S (repeatWord w k) = (gdWordMap S w)^[k]
  | 0 => ⟨⟨trivial, rfl⟩, rfl⟩
  | k + 1 => by
      obtain ⟨⟨hadm, hterm⟩, hmap⟩ := repeatWord_spec I T S hw_adm hw_term k
      exact ⟨⟨isAdmissibleGDFrom_append.mpr ⟨hw_adm, by rw [hw_term]; exact hadm⟩,
        by change gdPathTerm T i (w ++ repeatWord w k) = i
           rw [gdPathTerm_append, hw_term, hterm]⟩,
        by rw [repeatWord, gdWordMap_append, hmap, iterate_succ']⟩

end PrefixFreeCutsets

/-- For any strongly connected bi-Lipschitz GDIFS in $\mathbb{R}^d$ satisfying the strong separation
condition and the bounded distortion property, all component attractors `𝒢.attractor i` and
`𝒢.attractor j` are bi-Lipschitz equivalent. -/
theorem theorem_2_6 {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (hconn : IsStronglyConnected 𝒢.I 𝒢.T) (hbi : 𝒢.IsBiLipschitzGDIFS)
    (hssc : 𝒢.SatisfiesSSC) (hbdp : 𝒢.SatisfiesBDP)
    (i j : V) : AreBiLipschitzEquiv (𝒢.attractor i) (𝒢.attractor j) := by
  classical
  let hinj := injective_of_isBiLipschitzGDIFS 𝒢 hbi
  by_cases hbranch : ∃ (v₀ : V) (e₀ e₁ : Gamma),
      e₀ ∈ gdEdgesFrom 𝒢.I v₀ ∧ e₁ ∈ gdEdgesFrom 𝒢.I v₀ ∧ e₀ ≠ e₁
  · obtain ⟨v₀, e₀, e₁, he₀, he₁, hee⟩ := hbranch
    have hd1 : 1 ≤ d := by
      by_contra hd0; obtain rfl : d = 0 := by omega
      obtain ⟨y₀, hy₀⟩ := 𝒢.attractor_nonempty (𝒢.T e₀)
      obtain ⟨y₁, hy₁⟩ := 𝒢.attractor_nonempty (𝒢.T e₁)
      have h0eq : 𝒢.S e₀ y₀ = 𝒢.S e₁ y₁ := (WithLp.equiv 2 (Fin 0 → ℝ)).injective
        (Subsingleton.elim ((WithLp.equiv 2 (Fin 0 → ℝ)) (𝒢.S e₀ y₀))
          ((WithLp.equiv 2 (Fin 0 → ℝ)) (𝒢.S e₁ y₁)))
      exact disjoint_left.mp (hssc v₀ e₀ e₁ he₀ he₁ hee) ⟨y₀, hy₀, rfl⟩ (h0eq ▸ ⟨y₁, hy₁, rfl⟩)
    have hnt := nontrivial_euclideanSpace_of_one_le hd1; obtain ⟨K, hK_pos, hK⟩ := hbdp
    have hbi_w : ∀ w : List Gamma, ∃ a : ℝ≥0,
        0 < a ∧ BiLipschitzWith a (𝒢.maxRatio ^ w.length) (gdWordMap 𝒢.S w) := fun w ↦ by
      have hα := lowerLipschitzConst_gdWordMap_pos 𝒢 hbi w
      refine ⟨Real.toNNReal (Metric.lowerLipschitzConst (gdWordMap 𝒢.S w))⁻¹,
        Real.toNNReal_pos.mpr (inv_pos.mpr hα),
        antilipschitzWith_iff_le_mul_dist.mpr fun x y ↦ ?_, 𝒢.lipschitzWith_gdWordMap w⟩
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hα.le), inv_mul_eq_div, le_div_iff₀' hα]
      exact Metric.mul_dist_le_dist_of_lowerLipschitzConst _ x y
    have hself : ∀ k : V, ∃ (L₀ L₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (C : Set (EuclideanSpace ℝ (Fin d))) (a₀ r₀ a₁ r₁ : ℝ≥0),
        0 < a₀ ∧ r₀ < 1 ∧ BiLipschitzWith a₀ r₀ L₀ ∧ 0 < a₁ ∧ r₁ < 1 ∧ BiLipschitzWith a₁ r₁ L₁ ∧
        IsCompact C ∧ 𝒢.attractor k = L₀ '' 𝒢.attractor k ∪ (L₁ '' 𝒢.attractor k ∪ C) ∧
        Disjoint (L₀ '' 𝒢.attractor k) (L₁ '' 𝒢.attractor k) ∧
        Disjoint (L₀ '' 𝒢.attractor k) C ∧ Disjoint (L₁ '' 𝒢.attractor k) C ∧
        (∃ K' : ℝ, 0 < K' ∧ ∀ n : ℕ,
          Metric.lipschitzSeminorm (L₁^[n]) ≤ K' * Metric.lowerLipschitzConst (L₁^[n])) := by
      intro k
      obtain ⟨W₁, w₀, b₁, hW₁, hw₀_mem₁, hb₁_mem₁, hw₀b₁_ne, hw₀_ne, -, -, -, hw₀_term, -⟩ :=
        exists_cutset_splitBranch 𝒢 hconn he₀ he₁ hee
          (isCutset_singleton_nil 𝒢 k) (Finset.mem_singleton_self []) k
      obtain ⟨W₂, w₁, _, hW₂, hw₁_mem₂, -, -, hw₁_ne, -, hb₁_w₁, -, hw₁_term, hpres₂⟩ :=
        exists_cutset_splitBranch 𝒢 hconn he₀ he₁ hee hW₁ hb₁_mem₁ k
      have hw₀_mem₂ := hpres₂ w₀ hw₀_mem₁ hw₀b₁_ne
      have hw₀₁_ne : w₀ ≠ w₁ := fun h ↦ hW₁.pfree b₁ hb₁_mem₁ w₀ hw₀_mem₁ hw₀b₁_ne.symm (h ▸ hb₁_w₁)
      obtain ⟨a₀, ha₀, hbi_w₀⟩ := hbi_w w₀; obtain ⟨a₁, ha₁, hbi_w₁⟩ := hbi_w w₁
      let Wrest := (W₂.erase w₀).erase w₁
      let C := ⋃ w ∈ Wrest, gdCell 𝒢.T 𝒢.S 𝒢.attractor k w
      have hc₀ : gdCell 𝒢.T 𝒢.S 𝒢.attractor k w₀ = gdWordMap 𝒢.S w₀ '' 𝒢.attractor k := by
        rw [gdCell_def, hw₀_term]
      have hc₁ : gdCell 𝒢.T 𝒢.S 𝒢.attractor k w₁ = gdWordMap 𝒢.S w₁ '' 𝒢.attractor k := by
        rw [gdCell_def, hw₁_term]
      have hpd : ∀ u ∈ W₂, ∀ v ∈ W₂, u ≠ v →
          Disjoint (gdCell 𝒢.T 𝒢.S 𝒢.attractor k u) (gdCell 𝒢.T 𝒢.S 𝒢.attractor k v) :=
        fun u hu v hv huv ↦ disjoint_gdCell_of_not_prefix 𝒢 hssc hinj
          (hW₂.adm u hu) (hW₂.adm v hv) (hW₂.pfree u hu v hv huv) (hW₂.pfree v hv u hu huv.symm)
      refine ⟨gdWordMap 𝒢.S w₀, gdWordMap 𝒢.S w₁, C, a₀, 𝒢.maxRatio ^ w₀.length,
        a₁, 𝒢.maxRatio ^ w₁.length, ha₀,
        pow_lt_one₀ 𝒢.maxRatio.coe_nonneg 𝒢.maxRatio_lt_one (List.length_pos_iff.mpr hw₀_ne).ne',
        hbi_w₀, ha₁, pow_lt_one₀ 𝒢.maxRatio.coe_nonneg 𝒢.maxRatio_lt_one
          (List.length_pos_iff.mpr hw₁_ne).ne', hbi_w₁,
        Wrest.isCompact_biUnion fun w _ ↦
          (𝒢.isCompact_attractor _).image (𝒢.lipschitzWith_gdWordMap w).continuous,
        ?_, by simpa only [hc₀, hc₁] using hpd w₀ hw₀_mem₂ w₁ hw₁_mem₂ hw₀₁_ne,
        ?_, ?_, ⟨K, hK_pos, fun n ↦ ?_⟩⟩
      · have hw₁_er := Finset.mem_erase.mpr ⟨hw₀₁_ne.symm, hw₁_mem₂⟩
        conv_lhs => rw [hW₂.cover, ← Finset.insert_erase hw₀_mem₂, Finset.set_biUnion_insert, hc₀,
          ← Finset.insert_erase hw₁_er, Finset.set_biUnion_insert, hc₁]
      · rw [← hc₀]; exact Set.disjoint_iUnion₂_right.mpr fun w hw ↦
          let hw_er := Finset.mem_of_mem_erase hw
          hpd w₀ hw₀_mem₂ w (Finset.mem_of_mem_erase hw_er) (Finset.ne_of_mem_erase hw_er).symm
      · rw [← hc₁]; exact Set.disjoint_iUnion₂_right.mpr fun w hw ↦
          hpd w₁ hw₁_mem₂ w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
            (Finset.ne_of_mem_erase hw).symm
      · obtain ⟨hadm_n, hmap_n⟩ := repeatWord_spec 𝒢.I 𝒢.T 𝒢.S (hW₂.adm w₁ hw₁_mem₂) hw₁_term n
        rw [← hmap_n]; exact hK k k (repeatWord w₁ n) hadm_n
    have hsurj_cut : ∀ k : V, ∃ W : Finset (List Gamma), IsCutset 𝒢 k W ∧
        ∀ m : V, ∃ w ∈ W, gdPathTerm 𝒢.T k w = m := by
      intro k
      suffices hS : ∀ S : Finset V, ∃ (W R : Finset (List Gamma)), IsCutset 𝒢 k W ∧ R ⊆ W ∧
          (∀ m ∈ S, ∃ r ∈ R, gdPathTerm 𝒢.T k r = m) ∧ (W \ R).Nonempty by
        obtain ⟨W, R, hW, hRW, hcov, -⟩ := hS Finset.univ
        exact ⟨W, hW, fun m ↦ let ⟨r, hr, hm⟩ := hcov m (Finset.mem_univ m); ⟨r, hRW hr, hm⟩⟩
      intro S; induction S using Finset.induction_on with
      | empty =>
          obtain ⟨hW₁, -, hnew₁⟩ :=
            isCutset_splitLeaf 𝒢 (isCutset_singleton_nil 𝒢 k) (Finset.mem_singleton_self [])
          obtain ⟨η₀, hη₀⟩ := 𝒢.edgesFrom_nonempty k
          exact ⟨_, ∅, hW₁, Finset.empty_subset _, by simp,
            ⟨[η₀], Finset.mem_sdiff.mpr ⟨by simpa using hnew₁ η₀ hη₀, by simp⟩⟩⟩
      | insert m₀ S _ ih =>
          obtain ⟨W, R, hW, hRW, hcov, u, hu_sdiff⟩ := ih
          obtain ⟨huW, huR⟩ := Finset.mem_sdiff.mp hu_sdiff
          obtain ⟨W', r_new, b_leaf, hW', hr_mem, hb_mem, hrb_ne, -, -, -, hu_b, hr_term, hpres⟩ :=
            exists_cutset_splitBranch 𝒢 hconn he₀ he₁ hee hW huW m₀
          have hR_sub : R ⊆ W' := fun r hr ↦ hpres r (hRW hr) fun h ↦ huR (h ▸ hr)
          have hb_not_R : b_leaf ∉ R := fun hbR ↦
            hW.pfree u huW b_leaf (hRW hbR) (fun h ↦ huR (h ▸ hbR)) hu_b
          refine ⟨W', insert r_new R, hW', Finset.insert_subset hr_mem hR_sub, fun m hm ↦ ?_,
            ⟨b_leaf, Finset.mem_sdiff.mpr ⟨hb_mem, by simp [hb_not_R, hrb_ne.symm]⟩⟩⟩
          rcases Finset.mem_insert.mp hm with rfl | hmS
          · exact ⟨r_new, Finset.mem_insert_self _ _, hr_term⟩
          · obtain ⟨r, hr, hrm⟩ := hcov m hmS; exact ⟨r, Finset.mem_insert_of_mem hr, hrm⟩
    let step : ℝ := 2 * Metric.diam 𝒢.gdSet + 1
    have hstep_pos : 0 < step := by have := Metric.diam_nonneg (s := 𝒢.gdSet); linarith
    let eV := Fintype.equivFin V
    let shiftVec : V → EuclideanSpace ℝ (Fin d) :=
      fun m ↦ ((eV m : ℕ) : ℝ) • (step • EuclideanSpace.single ⟨0, hd1⟩ 1)
    let Y : V → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦ (· + shiftVec m) '' 𝒢.attractor m
    have hY_disj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint Y := by
      intro m₁ _ m₂ _ hne; change Disjoint (Y m₁) (Y m₂); rw [disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      have h0 : (EuclideanSpace.single ⟨0, hd1⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) ⟨0, hd1⟩ = 1 :=
        by simp
      have hcoord : x₁ ⟨0, hd1⟩ + ((eV m₁ : ℕ) : ℝ) * step =
          x₂ ⟨0, hd1⟩ + ((eV m₂ : ℕ) : ℝ) * step := by
        simpa only [shiftVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, mul_one] using
          congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd1⟩) heq.symm
      have hdiff := Metric.dist_le_diam_of_mem 𝒢.isCompact_gdSet.isBounded
        (𝒢.attractor_subset_gdSet m₁ hx₁) (𝒢.attractor_subset_gdSet m₂ hx₂)
      have hcoord_le : |x₂ ⟨0, hd1⟩ - x₁ ⟨0, hd1⟩| ≤ dist x₁ x₂ := by
        rw [abs_sub_comm, ← Real.dist_eq, dist_eq_norm, dist_eq_norm]
        exact PiLp.norm_apply_le (x₁ - x₂) ⟨0, hd1⟩
      have habs_ge : (1 : ℝ) ≤ |((eV m₁ : ℕ) : ℝ) - ((eV m₂ : ℕ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs
          (sub_ne_zero.mpr (Nat.cast_injective.ne fun h ↦ hne (eV.injective (Fin.ext h))))
      have hlin : (((eV m₁ : ℕ) : ℝ) - ((eV m₂ : ℕ) : ℝ)) * step = x₂ ⟨0, hd1⟩ - x₁ ⟨0, hd1⟩ := by
        linarith
      have hprod : |((eV m₁ : ℕ) : ℝ) - ((eV m₂ : ℕ) : ℝ)| * step =
          |x₂ ⟨0, hd1⟩ - x₁ ⟨0, hd1⟩| := by rw [← abs_of_pos hstep_pos, ← abs_mul, hlin]
      nlinarith
    have hall : ∀ k : V, AreBiLipschitzEquiv (𝒢.attractor k) (⋃ m ∈ Finset.univ, Y m) := by
      intro k; obtain ⟨W, hW, hcov⟩ := hsurj_cut k
      let Wof : V → Finset (List Gamma) := fun m ↦ W.filter fun w ↦ gdPathTerm 𝒢.T k w = m
      let X : V → Set (EuclideanSpace ℝ (Fin d)) :=
        fun m ↦ ⋃ w ∈ Wof m, gdWordMap 𝒢.S w '' 𝒢.attractor m
      have hAk_eq : 𝒢.attractor k = ⋃ m ∈ Finset.univ, X m := by
        rw [hW.cover]; ext x
        simp only [mem_iUnion, exists_prop, Finset.mem_univ, true_and, X, Wof,
          Finset.mem_filter, gdCell_def]
        exact ⟨fun ⟨w, hwW, hx⟩ ↦ ⟨gdPathTerm 𝒢.T k w, w, ⟨hwW, rfl⟩, hx⟩,
          fun ⟨m, w, ⟨hwW, hm⟩, hx⟩ ↦ ⟨w, hwW, hm ▸ hx⟩⟩
      rw [hAk_eq]
      refine AreBiLipschitzEquiv.biUnion_of_isCompact_pairwiseDisjoint Finset.univ
        (fun m _ ↦ (Wof m).isCompact_biUnion fun w _ ↦
          (𝒢.isCompact_attractor m).image (𝒢.lipschitzWith_gdWordMap w).continuous)
        (fun m _ ↦ (𝒢.isCompact_attractor m).image (continuous_add_const _))
        (fun m₁ _ m₂ _ hne ↦ Set.disjoint_iUnion₂_left.mpr fun w₁ hw₁ ↦
          Set.disjoint_iUnion₂_right.mpr fun w₂ hw₂ ↦ by
            obtain ⟨hw₁W, hm₁⟩ := Finset.mem_filter.mp hw₁
            obtain ⟨hw₂W, hm₂⟩ := Finset.mem_filter.mp hw₂
            have hw₁₂ : w₁ ≠ w₂ :=
              fun h ↦ hne (hm₁.symm.trans ((congrArg (gdPathTerm 𝒢.T k) h).trans hm₂))
            simpa only [gdCell_def, hm₁, hm₂] using disjoint_gdCell_of_not_prefix 𝒢 hssc hinj
              (hW.adm w₁ hw₁W) (hW.adm w₂ hw₂W) (hW.pfree w₁ hw₁W w₂ hw₂W hw₁₂)
              (hW.pfree w₂ hw₂W w₁ hw₁W hw₁₂.symm))
        hY_disj (fun m _ ↦ ?_)
      obtain ⟨w₀, hw₀W, hm₀⟩ := hcov m
      obtain ⟨L₀, L₁, C, a₀, r₀, a₁, r₁, ha₀, hr₀, hL₀, ha₁, hr₁, hL₁,
        hC_comp, hdecomp, hd01, hd0C, hd1C, hbdp₁⟩ := hself m
      exact (areBiLipschitzEquiv_biUnion_of_selfSimilarBDP ha₀ hL₀ ha₁ hr₁ hL₁
        (𝒢.isCompact_attractor m) hC_comp hdecomp hd01 hd0C hd1C hbdp₁
        (Wof m) ⟨w₀, Finset.mem_filter.mpr ⟨hw₀W, hm₀⟩⟩
        (fun w _ ↦ let ⟨a, ha, hbiw⟩ := hbi_w w; ⟨a, 𝒢.maxRatio ^ w.length, ha, hbiw⟩)
        (fun w₁ hw₁ w₂ hw₂ hw₁₂ ↦ by
          obtain ⟨hw₁W, hm₁⟩ := Finset.mem_filter.mp hw₁
          obtain ⟨hw₂W, hm₂⟩ := Finset.mem_filter.mp hw₂
          simpa only [gdCell_def, hm₁, hm₂] using disjoint_gdCell_of_not_prefix 𝒢 hssc hinj
            (hW.adm w₁ hw₁W) (hW.adm w₂ hw₂W) (hW.pfree w₁ hw₁W w₂ hw₂W hw₁₂)
            (hW.pfree w₂ hw₂W w₁ hw₁W hw₁₂.symm))).symm.trans
        (AreBiLipschitzEquiv.image_of_biLipschitzWith (𝒢.attractor m) zero_lt_one
          (isometry_add_right (shiftVec m)).biLipschitzWith)
    exact (hall i).trans (hall j).symm
  · push Not at hbranch
    have hsub : ∀ k : V, (𝒢.attractor k).Subsingleton := by
      intro k x hx y hy
      obtain ⟨σ, rfl⟩ := 𝒢.exists_infiniteGDPath_codingLimit_eq hx
      obtain ⟨τ, rfl⟩ := 𝒢.exists_infiniteGDPath_codingLimit_eq hy
      congr 1; ext n
      induction n with
      | zero => exact hbranch k _ _ σ.init_zero τ.init_zero
      | succ n ih =>
          have hinit : 𝒢.I (σ.edge (n + 1)) = 𝒢.I (τ.edge (n + 1)) :=
            (σ.chain n).trans ((congrArg 𝒢.T ih).trans (τ.chain n).symm)
          exact hbranch (𝒢.I (σ.edge (n + 1))) _ _ rfl hinit.symm
    exact AreBiLipschitzEquiv.of_nonempty_subsingleton
      (𝒢.attractor_nonempty i) (hsub i) (𝒢.attractor_nonempty j) (hsub j)

/-! ### Joint Intended-Domain Verification -/

section ConcreteCantorPair

private noncomputable def lineUnit : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private theorem lineUnit_zero : lineUnit 0 = 1 := by simp [lineUnit]

/-- Two-vertex, four-edge middle-third Cantor similarity GDIFS in $\mathbb{R}^1$ with contractions
$x \mapsto \tfrac{1}{3} x$ and $x \mapsto \tfrac{1}{3} x + \tfrac{2}{3}$ swapping vertices on the
false branch. -/
noncomputable def cantorPairGDIFS : GraphDirectedIFS (Fin 2) (Fin 2 × Bool) 1 where
  I e := e.1
  T e := if e.2 then e.1 else 1 - e.1
  S e x := (1 / 3 : ℝ) • x + (if e.2 then (0 : ℝ) else 2 / 3) • lineUnit
  r _ := 1 / 3
  edgesFrom_nonempty i := ⟨(i, true), rfl⟩
  r_pos _ := by norm_num
  r_lt_one _ := by norm_num
  lipschitzWith e := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3),
      Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 1 / 3), le_refl]

private theorem dist_cantorPair_gdWordMap (w : List (Fin 2 × Bool))
    (x y : EuclideanSpace ℝ (Fin 1)) :
    dist (gdWordMap cantorPairGDIFS.S w x) (gdWordMap cantorPairGDIFS.S w y) =
      (1 / 3 : ℝ) ^ w.length * dist x y := by
  induction w with
  | nil => simp
  | cons e u ih =>
      rw [gdWordMap_cons, comp_apply, comp_apply, List.length_cons, pow_succ', mul_assoc, ← ih]
      simp only [cantorPairGDIFS, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]

private theorem attractor_cantorPair_bounds (i : Fin 2)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ cantorPairGDIFS.attractor i) :
    0 ≤ x 0 ∧ x 0 ≤ 1 := by
  let B : Set (EuclideanSpace ℝ (Fin 1)) := {z | 0 ≤ z 0 ∧ z 0 ≤ 1}
  obtain ⟨σ, rfl⟩ := cantorPairGDIFS.exists_infiniteGDPath_codingLimit_eq hx
  have hstep : ∀ w : List (Fin 2 × Bool), ∀ z ∈ B, gdWordMap cantorPairGDIFS.S w z ∈ B := by
    intro w; induction w with
    | nil => intro z hz; exact hz
    | cons e u ih =>
        intro z hz; rcases ih z hz with ⟨hlo, hhi⟩
        have happ : ∀ y : EuclideanSpace ℝ (Fin 1), (cantorPairGDIFS.S e y) 0 =
            (1 / 3 : ℝ) * y 0 + (if e.2 then (0 : ℝ) else 2 / 3) := fun y ↦ by
          simp only [cantorPairGDIFS, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            lineUnit_zero, mul_one]
        change 0 ≤ (cantorPairGDIFS.S e (gdWordMap cantorPairGDIFS.S u z)) 0 ∧
          (cantorPairGDIFS.S e (gdWordMap cantorPairGDIFS.S u z)) 0 ≤ 1
        rw [happ]
        cases e.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> constructor <;> linarith
  have hclosed : IsClosed B :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const)
  exact hclosed.mem_of_tendsto (cantorPairGDIFS.tendsto_gdWordMap_prefix_zero σ)
    (Eventually.of_forall fun m ↦ hstep (σ.prefix m) 0 ⟨le_rfl, zero_le_one⟩)

/-- Joint intended-domain witness: `cantorPairGDIFS` is strongly connected, bi-Lipschitz, and
satisfies both SSC and BDP, so all component attractors are nontrivial and bi-Lipschitz
equivalent via `theorem_2_6`. -/
theorem cantorPairGDIFS_biLipschitzEquiv (i j : Fin 2) :
    IsStronglyConnected cantorPairGDIFS.I cantorPairGDIFS.T ∧
      cantorPairGDIFS.IsBiLipschitzGDIFS ∧
      cantorPairGDIFS.SatisfiesSSC ∧
      cantorPairGDIFS.SatisfiesBDP ∧
      (cantorPairGDIFS.attractor i).Nontrivial ∧
      AreBiLipschitzEquiv (cantorPairGDIFS.attractor i) (cantorPairGDIFS.attractor j) := by
  have hnt1 : Nontrivial (EuclideanSpace ℝ (Fin 1)) := nontrivial_euclideanSpace_of_one_le le_rfl
  have hconn : IsStronglyConnected cantorPairGDIFS.I cantorPairGDIFS.T := by
    intro a b; fin_cases a <;> fin_cases b
    · exact ⟨[(0, true)], by simp, ⟨rfl, trivial⟩, rfl⟩
    · exact ⟨[(0, false)], by simp, ⟨rfl, trivial⟩, rfl⟩
    · exact ⟨[(1, false)], by simp, ⟨rfl, trivial⟩, rfl⟩
    · exact ⟨[(1, true)], by simp, ⟨rfl, trivial⟩, rfl⟩
  have hbi : cantorPairGDIFS.IsBiLipschitzGDIFS := fun e ↦
    (by norm_num : (0 : ℝ) < 1 / 3).trans_le (Metric.le_lowerLipschitzConst_of_forall fun x y ↦ by
      simpa only [List.length_singleton, pow_one, gdWordMap_singleton] using
        (dist_cantorPair_gdWordMap [e] x y).symm.le)
  have hssc : cantorPairGDIFS.SatisfiesSSC := by
    intro k e₁ e₂ he₁ he₂ hne; rw [disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hz⟩
    obtain ⟨hy₁0, hy₁1⟩ := attractor_cantorPair_bounds (cantorPairGDIFS.T e₁) hy₁
    obtain ⟨hy₂0, hy₂1⟩ := attractor_cantorPair_bounds (cantorPairGDIFS.T e₂) hy₂
    have hz0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hz
    rcases e₁ with ⟨a₁, b₁⟩; rcases e₂ with ⟨a₂, b₂⟩
    have ha₁ : a₁ = k := he₁; have ha₂ : a₂ = k := he₂; subst ha₁; subst ha₂
    have hb : b₁ ≠ b₂ := fun h ↦ hne (Prod.ext rfl h)
    simp only [cantorPairGDIFS, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      lineUnit_zero, mul_one] at hz0
    cases b₁ <;> cases b₂ <;> first
      | exact hb rfl
      | (simp only [↓reduceIte, Bool.false_eq_true] at hz0; linarith)
  have hbdp : cantorPairGDIFS.SatisfiesBDP := by
    refine ⟨1, zero_lt_one, fun u v w _ ↦ ?_⟩
    rw [one_mul]
    exact (Metric.lipschitzSeminorm_le_of_forall (by positivity)
        fun x y ↦ (dist_cantorPair_gdWordMap w x y).le).trans
      (Metric.le_lowerLipschitzConst_of_forall fun x y ↦ (dist_cantorPair_gdWordMap w x y).symm.le)
  have hA_nt : (cantorPairGDIFS.attractor i).Nontrivial := by
    obtain ⟨y₁, hy₁⟩ := cantorPairGDIFS.attractor_nonempty (cantorPairGDIFS.T (i, true))
    obtain ⟨y₂, hy₂⟩ := cantorPairGDIFS.attractor_nonempty (cantorPairGDIFS.T (i, false))
    have hm₁ : cantorPairGDIFS.S (i, true) y₁ ∈ cantorPairGDIFS.attractor i := by
      rw [cantorPairGDIFS.attractor_eq_biUnion_edgesFrom i]
      exact mem_iUnion₂.mpr ⟨(i, true), rfl, y₁, hy₁, rfl⟩
    have hm₂ : cantorPairGDIFS.S (i, false) y₂ ∈ cantorPairGDIFS.attractor i := by
      rw [cantorPairGDIFS.attractor_eq_biUnion_edgesFrom i]
      exact mem_iUnion₂.mpr ⟨(i, false), rfl, y₂, hy₂, rfl⟩
    refine ⟨_, hm₁, _, hm₂, fun heq ↦ disjoint_left.mp
      (hssc i (i, true) (i, false) rfl rfl (by simp)) ⟨y₁, hy₁, rfl⟩ (heq ▸ ⟨y₂, hy₂, rfl⟩)⟩
  exact ⟨hconn, hbi, hssc, hbdp, hA_nt, theorem_2_6 cantorPairGDIFS hconn hbi hssc hbdp i j⟩

end ConcreteCantorPair

end Papers.arxiv_2605_19097

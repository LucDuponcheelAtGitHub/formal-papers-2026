module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Bergermann, Francesco Gravili, Valeria
   Simoncini, Martin Stoll, "Edge-based Katz centralities for spatio-temporal multiplex
   networks", arXiv:2609.24638 (v2), https://arxiv.org/abs/2609.24638. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2609_24638.BlockChainDecay
public import Papers.arxiv_2609_24638.BlockInverse

/-!
# Multi-Event, Masked-Network, and Four-Layer Resolvent Block Decay

This module builds on the single-matrix resolvent decay bounds in `ResolventDecay` and the
single-chain rank-2 factorization and decay bounds in `BlockChainDecay` to formalize the
supra-adjacency resolvent bridge, the multi-event minimum-distance bound, the mixed up- and
downdate masked-network block decay theorem, and the four-layer multiplex block identities and
decay inequalities from Section 4 of Bergermann, Gravili, Simoncini, and Stoll (*Edge-based Katz
centralities for spatio-temporal multiplex networks*, `arXiv:2609.24638v2`), verified under
standard Lean axioms.

## Main declarations

* `blockEntry_resolvent_failureAwareSupraMatrix_eq_blockProductChain` and
  `blockEntry_resolvent_failureAwareSupraMatrix_mulVec_one_euclidNorm_le`: direct bridge and
  exponential Euclidean norm decay bound for the `(k, ℓ)` block of `K(M_L)`.
* `multiEventBlockProductChain_mulVec_one_euclidNorm_le`: generalization of the single-chain
  block decay bound in `BlockChainDecay` to multi-edge rank-2 update sums
  `W_m = ∑ e ∈ S_m, ±(e_{i_{m,e}} a_{m,e}ᵀ + a_{m,e} e_{i_{m,e}}ᵀ)` controlled by the
  minimum consecutive support distance `d_min m`.
* `maskedLayerMatrix_isHermitian`, `maskedBlockProductChain_mulVec_one_euclidNorm_le`, and
  `maskedSupraMatrix_resolvent_blockEntry_mulVec_one_euclidNorm_le`: mixed single-edge
  downdate/update decay theorems for matrix-free masked networks `A_n = α D_n Ã D_n` with
  `W_m = A_{m+1} - A_m`, proved via `blockProductChain_mulVec_one_euclidNorm_le_of_nonneg_le`.
* `blockProductChain_two_eq`, `blockProductChain_zero_two_mulVec_one`,
  `blockProductChain_one_three_mulVec_one`, and `blockProductChain_zero_three_mulVec_one`:
  two-step and four-layer explicit block resolvent formulas.
* `fourLayer_block_zero_two_decay`, `fourLayer_block_one_three_decay`,
  `fourLayer_block_zero_three_decay`, and `fourBlockSystem_resolvent_decay`: explicit four-layer
  decay bounds with no `α g_max ≤ c_α` restriction.
* `nonvacuity_fourLayer_block_zero_three_decay`: non-vacuity witness on the 3-vertex path graph
  `P_3` with `c_α = 1 / 2`, `α = 1 / 3`, and `g_max = 2` (so `α g_max = 2 / 3 > c_α`).

## Source correspondence

* Section 4, Lemma 4.4 and Lemma 4.5:
  formalized in `Papers.arxiv_2609_24638.ResolventDecay`.
* Section 4, Proposition 4.7 and
  Appendix B (, Steps 1–4): formalized in
  `Papers.arxiv_2609_24638.BlockChainDecay` and bridged to `failureAwareSupraMatrix` in
  `blockEntry_resolvent_failureAwareSupraMatrix_eq_blockProductChain` and
  `blockEntry_resolvent_failureAwareSupraMatrix_mulVec_one_euclidNorm_le`.
* Section 4, Remark 4.8: `multiEventBlockProductChain_mulVec_one_euclidNorm_le`.
* Section 4, Lemma 4.2, Example 4.9, and Section 6.3
  (`A_ℓ = α D_ℓ Ã D_ℓ`): `maskedBlockProductChain_mulVec_one_euclidNorm_le`,
  `maskedSupraMatrix_resolvent_blockEntry_mulVec_one_euclidNorm_le`,
  `blockProductChain_two_eq`, `blockProductChain_zero_two_mulVec_one`,
  `blockProductChain_one_three_mulVec_one`, `blockProductChain_zero_three_mulVec_one`,
  `fourLayer_block_zero_two_decay`, `fourLayer_block_one_three_decay`,
  `fourLayer_block_zero_three_decay`, `fourBlockSystem_resolvent_decay`, and
  `nonvacuity_fourLayer_block_zero_three_decay`.

## Formalization Notes

* Lemma 4.2 (, `main.tex:351-356`): `resolvent_mul_sub_mul_resolvent` and
  `blockProductChain_two_eq` require `IsUnit (1 - (A + W))` rather than `IsUnit (1 - (A - W))`.
* Lemma 4.5 (, Equation `(4.2)`) and Proposition 4.7
  (, Equation `(4.4)`): `decayConst` and `blockDecayPrefactor`
  (defined in `ResolventDecay` and `BlockChainDecay`) incorporate the diagonal branch
  `1 / (1 - c_α)` and the Appendix B prefactor
  `(√2 (1 + α g_max)^2 / (1 - c_α)) * (2(1 + α g_max) C)^{ℓ - k - 1} * [c_ℓ]_max`.
-/

public section

namespace Papers.arxiv_2609_24638

open scoped Matrix

section SupraMatrixDecayBridge

private lemma list_range_prod_eq_range' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : ℕ → Matrix ι ι ℝ) {L : ℕ} (s n : ℕ) (hsn : s + n ≤ L) :
    ((List.range n).map fun d ↦
        if _h : s + d < L then resolvent (A (s + d)) * W (s + d) else 1).prod =
      ((List.range' s n).map fun m ↦ resolvent (A m) * W m).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.range'_concat, Nat.one_mul, List.map_append, List.map_append,
      List.prod_append, List.prod_append, List.map_singleton, List.map_singleton,
      List.prod_singleton, List.prod_singleton, ih (by omega)]
    have hlt : s + n < L := by omega
    simp [hlt]

/-- Upper-triangular block `(k, ℓ)` (`k ≤ ℓ`) of the resolvent `K(M_L)` coincides with
`blockProductChain A W k.1 ℓ.1`. -/
theorem blockEntry_resolvent_failureAwareSupraMatrix_eq_blockProductChain
    {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℝ} (W : ℕ → Matrix ι ι ℝ)
    (hunit : ∀ m : Fin L, IsUnit (1 - A m.1))
    {k ℓ : Fin L} (hkl : k ≤ ℓ) :
    blockEntry
        (resolvent (failureAwareSupraMatrix (fun m : Fin L ↦ A m.1) (fun m : Fin L ↦ W m.1)))
        k ℓ =
      blockProductChain A W k.1 ℓ.1 := by
  rw [blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit hkl,
    blockChainProd_def, blockProductChain_def,
    list_range_prod_eq_range' A W k.1 (ℓ.1 - k.1) (by have := ℓ.isLt; omega)]

/-- Exponential Euclidean norm decay for the `(k, ℓ)` block (`k < ℓ`) of the failure-aware
supra-adjacency resolvent `K(M_L)` applied to `1`. -/
theorem blockEntry_resolvent_failureAwareSupraMatrix_mulVec_one_euclidNorm_le
    {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A W B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ}
    {idx : ℕ → ι} {cα α cmax : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (hcmax : 0 ≤ cmax)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (i : ι), (hA_herm n).eigenvalues i ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (hB_entry : ∀ n (u v : ι), |B n u v| ≤ α) (hs_bound : ∀ n, |s n| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    {k ℓ : Fin L} (hkl : k < ℓ)
    (hW : ∀ m ∈ Finset.Ico k.1 ℓ.1, W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m))
    (hBA : ∀ m ∈ Finset.Ico k.1 (ℓ.1 - 1), B m = A (m + 1) ∨ B (m + 1) = A (m + 1))
    (hreach : ∀ m ∈ Finset.Ico k.1 (ℓ.1 - 1), G.Reachable (idx m) (idx (m + 1)))
    (hkatz : ∀ i : ι, |katzCentrality (A ℓ.1) i| ≤ cmax) :
    euclidNorm
        (blockEntry
          (resolvent (failureAwareSupraMatrix (fun m : Fin L ↦ A m.1) (fun m : Fin L ↦ W m.1)))
          k ℓ *ᵥ 1) ≤
      blockDecayPrefactor cα α gmax k.1 ℓ.1 cmax * (decayRate cα) ^
        (∑ m ∈ Finset.Ico k.1 (ℓ.1 - 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
  have hunit : ∀ m : Fin L, IsUnit (1 - A m.1) := fun m ↦
    resolvent_isUnit_of_eigenvalues_Icc (hA_herm m.1) hc1 (hA_spec m.1)
  rw [blockEntry_resolvent_failureAwareSupraMatrix_eq_blockProductChain W hunit (le_of_lt hkl)]
  exact blockProductChain_mulVec_one_euclidNorm_le hc0 hc1 hα hcmax hA_herm hA_spec hA_supp
    hB_diag hB_supp hB_entry hs_bound hdeg hkl hW hBA hreach hkatz

end SupraMatrixDecayBridge

section MultiEventAndMaskedDecay

universe u

private lemma euclidNorm_finset_sum_le {ι γ : Type*} [Fintype ι]
    (T : Finset γ) (g : γ → ι → ℝ) :
    euclidNorm (∑ f ∈ T, g f) ≤ ∑ f ∈ T, euclidNorm (g f) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (euclidNorm_add_le _ _) (add_le_add_right ih _)

private lemma blockProductChain_sum_expand {ι : Type*} {β : Type u} [Fintype ι] [DecidableEq ι]
    (A W : ℕ → Matrix ι ι ℝ)
    (S : ℕ → Finset β) (B : ℕ → β → Matrix ι ι ℝ) (s : ℕ → β → ℝ) (idx : ℕ → β → ι)
    (e0 : β) (n k : ℕ)
    (hW : ∀ m ∈ Finset.Ico k (k + n),
      W m = ∑ e ∈ S m, singleEdgeRankTwoUpdate (s m e) (B m e) (idx m e)) :
    ∃ (γ : Type u) (T : Finset γ) (pick : γ → ℕ → β),
      (T.card : ℝ) = (∏ m ∈ Finset.Ico k (k + n), ((S m).card : ℝ)) ∧
      (∀ f ∈ T, ∀ m ∈ Finset.Ico k (k + n), pick f m ∈ S m) ∧
      blockProductChain A W k (k + n) *ᵥ 1 =
        ∑ f ∈ T, blockProductChain A
          (fun m ↦ singleEdgeRankTwoUpdate (s m (pick f m)) (B m (pick f m)) (idx m (pick f m)))
          k (k + n) *ᵥ 1 := by
  induction n generalizing k with
  | zero =>
    refine ⟨PUnit.{u + 1}, {PUnit.unit}, fun _ _ ↦ e0, by simp, ?_, by simp⟩
    intro _ _ m hm; simp at hm
  | succ n ihn =>
    have hW_tail : ∀ m ∈ Finset.Ico (k + 1) ((k + 1) + n),
        W m = ∑ e ∈ S m, singleEdgeRankTwoUpdate (s m e) (B m e) (idx m e) :=
      fun m hm ↦ by
        have hm' := Finset.mem_Ico.mp hm
        exact hW m (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    obtain ⟨γ, T', pick', hcard', hmem', heq'⟩ := ihn (k + 1) hW_tail
    refine ⟨β × γ, S k ×ˢ T',
      fun p m ↦ if m = k then p.1 else pick' p.2 m, ?_, ?_, ?_⟩
    · have hprod_split :
          ∏ m ∈ Finset.Ico k (k + (n + 1)), ((S m).card : ℝ) =
            ((S k).card : ℝ) * ∏ m ∈ Finset.Ico (k + 1) ((k + 1) + n), ((S m).card : ℝ) := by
        rw [Finset.prod_eq_prod_sdiff_singleton_mul
          (Finset.left_mem_Ico.mpr (by omega : k < k + (n + 1)))]
        have hsdiff : Finset.Ico k (k + (n + 1)) \ {k} = Finset.Ico (k + 1) ((k + 1) + n) := by
          ext m; simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hsdiff, mul_comm]
      rw [Finset.card_product, Nat.cast_mul, hcard', hprod_split]
    · intro p hp m hm
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      by_cases hmk : m = k
      · subst hmk; simpa using hp1
      · simp only [hmk, ↓reduceIte]
        have hm' := Finset.mem_Ico.mp hm
        exact hmem' p.2 hp2 m (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    · have hWk := hW k (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      rw [blockProductChain_succ_left A W (by omega : k < k + (n + 1)),
        show k + (n + 1) = (k + 1) + n by omega,
        ← Matrix.mulVec_mulVec, heq', hWk, Matrix.mul_sum, Matrix.sum_mulVec, Finset.sum_product]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      conv_rhs =>
        rw [blockProductChain_succ_left A _ (by omega : k < (k + 1) + n), ← Matrix.mulVec_mulVec]
      simp only [↓reduceIte]; congr 2
      rw [blockProductChain_def, blockProductChain_def]; congr 2
      refine List.map_congr_left fun m hm ↦ ?_
      have hmk : m ≠ k := by rcases List.mem_range'.mp hm with ⟨i, _, rfl⟩; omega
      simp [hmk]

/-- When each modification matrix `W_m` is a sum of single-edge rank-2 terms indexed by `S_m`,
`‖X_{k,ℓ} 1‖₂` is bounded by the product of event counts times the decay bound evaluated at the
minimum consecutive support distances `d_min m`. -/
theorem multiEventBlockProductChain_mulVec_one_euclidNorm_le
    {ι : Type*} {β : Type u} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A W : ℕ → Matrix ι ι ℝ}
    (S : ℕ → Finset β) (B : ℕ → β → Matrix ι ι ℝ) (s : ℕ → β → ℝ) (idx : ℕ → β → ι)
    {cα α cmax : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (hcmax : 0 ≤ cmax)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hB_diag : ∀ n (e : β) (u : ι), B n e u u = 0)
    (hB_supp : ∀ n (e : β) (u v : ι), u ≠ v → ¬G.Adj u v → B n e u v = 0)
    (hB_entry : ∀ n (e : β) (u v : ι), |B n e u v| ≤ α)
    (hs_bound : ∀ n (e : β), |s n e| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    {k ℓ : ℕ} (hkl : k < ℓ)
    (hW : ∀ m ∈ Finset.Ico k ℓ,
      W m = ∑ e ∈ S m, singleEdgeRankTwoUpdate (s m e) (B m e) (idx m e))
    (hBA : ∀ m ∈ Finset.Ico k (ℓ - 1), ∀ e ∈ S m, ∀ e' ∈ S (m + 1),
      B m e = A (m + 1) ∨ B (m + 1) e' = A (m + 1))
    (d_min : ℕ → ℕ)
    (hd_min : ∀ m ∈ Finset.Ico k (ℓ - 1), ∀ e ∈ S m, ∀ e' ∈ S (m + 1),
      G.Reachable (idx m e) (idx (m + 1) e') ∧
        d_min m ≤ G.dist (idx m e) (idx (m + 1) e'))
    (hkatz : ∀ i : ι, |katzCentrality (A ℓ) i| ≤ cmax) :
    euclidNorm (blockProductChain A W k ℓ *ᵥ 1) ≤
      (∏ m ∈ Finset.Ico k ℓ, ((S m).card : ℝ)) *
        blockDecayPrefactor cα α gmax k ℓ cmax *
        (decayRate cα) ^ (∑ m ∈ Finset.Ico k (ℓ - 1), ((d_min m : ℤ) - 1)) := by
  by_cases hempty : ∃ m ∈ Finset.Ico k ℓ, S m = ∅
  · rcases hempty with ⟨m0, hm0, hSm0⟩
    have hWm0 : W m0 = 0 := by rw [hW m0 hm0, hSm0, Finset.sum_empty]
    have hm0' := Finset.mem_Ico.mp hm0
    have hmem_m0 : m0 ∈ List.range' k (ℓ - k) := by
      rw [List.mem_range']; exact ⟨m0 - k, by omega, by omega⟩
    have hprod0 : ((List.range' k (ℓ - k)).map fun m ↦ resolvent (A m) * W m).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨m0, hmem_m0, by rw [hWm0, mul_zero]⟩)
    have hcard0 : ∏ m ∈ Finset.Ico k ℓ, ((S m).card : ℝ) = 0 :=
      Finset.prod_eq_zero hm0 (by simp [hSm0])
    simp [blockProductChain_def, hprod0, hcard0]
  · push Not at hempty
    obtain ⟨e0, _⟩ := hempty k (Finset.mem_Ico.mpr ⟨le_rfl, hkl⟩)
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hkl
    have hℓ_eq : ℓ = k + (n + 1) := by omega
    subst hℓ_eq
    obtain ⟨γ, T, pick, hcard, hmem, heq⟩ :=
      blockProductChain_sum_expand A W S B s idx e0 (n + 1) k hW
    have hpref_nonneg : 0 ≤ blockDecayPrefactor cα α gmax k (k + (n + 1)) cmax := by
      rw [blockDecayPrefactor_def]
      have : 0 < 1 - cα := sub_pos.mpr hc1
      have : 0 < decayConst cα := decayConst_pos hc1
      positivity
    rw [heq]; refine le_trans (euclidNorm_finset_sum_le T _) ?_
    calc
      ∑ f ∈ T, euclidNorm (blockProductChain A
          (fun m ↦ singleEdgeRankTwoUpdate (s m (pick f m)) (B m (pick f m)) (idx m (pick f m)))
          k (k + (n + 1)) *ᵥ 1)
          ≤ ∑ _f ∈ T, blockDecayPrefactor cα α gmax k (k + (n + 1)) cmax *
              (decayRate cα) ^
                (∑ m ∈ Finset.Ico k (k + (n + 1) - 1), ((d_min m : ℤ) - 1)) := by
            refine Finset.sum_le_sum fun f hf ↦ ?_
            have hsingle := blockProductChain_mulVec_one_euclidNorm_le
              (B := fun m ↦ B m (pick f m)) (s := fun m ↦ s m (pick f m))
              (idx := fun m ↦ idx m (pick f m))
              hc0 hc1 hα hcmax hA_herm hA_spec hA_supp
              (fun m u ↦ hB_diag m (pick f m) u)
              (fun m u v huv hnadj ↦ hB_supp m (pick f m) u v huv hnadj)
              (fun m u v ↦ hB_entry m (pick f m) u v)
              (fun m ↦ hs_bound m (pick f m)) hdeg (by omega : k < k + (n + 1))
              (fun _ _ ↦ rfl)
              (fun m hm ↦ by
                have hm' := Finset.mem_Ico.mp hm
                exact hBA m hm _ (hmem f hf m (Finset.mem_Ico.mpr ⟨hm'.1, by omega⟩)) _
                  (hmem f hf (m + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)))
              (fun m hm ↦ by
                have hm' := Finset.mem_Ico.mp hm
                exact (hd_min m hm _ (hmem f hf m (Finset.mem_Ico.mpr ⟨hm'.1, by omega⟩)) _
                  (hmem f hf (m + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))).1)
              hkatz
            refine le_trans hsingle (mul_le_mul_of_nonneg_left ?_ hpref_nonneg)
            refine zpow_le_zpow_right_of_le_one₀ (decayRate_pos hc0 hc1)
              (le_of_lt (decayRate_lt_one cα)) (Finset.sum_le_sum fun m hm ↦ ?_)
            have hm' := Finset.mem_Ico.mp hm
            have hd := (hd_min m hm _ (hmem f hf m (Finset.mem_Ico.mpr ⟨hm'.1, by omega⟩)) _
              (hmem f hf (m + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))).2
            omega
      _ = (∏ m ∈ Finset.Ico k (k + (n + 1)), ((S m).card : ℝ)) *
            blockDecayPrefactor cα α gmax k (k + (n + 1)) cmax *
            (decayRate cα) ^
              (∑ m ∈ Finset.Ico k (k + (n + 1) - 1), ((d_min m : ℤ) - 1)) := by
          simp [Finset.sum_const, hcard, mul_assoc]

/-- Symmetry of the masked layer matrix `α D Ã D` whenever `Ã` is symmetric. -/
lemma maskedLayerMatrix_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (d : ι → ℝ) {Atilde : Matrix ι ι ℝ} (hsym : Atilde.IsSymm) :
    (maskedLayerMatrix α d Atilde).IsHermitian := by
  ext i j
  have hij : Atilde j i = Atilde i j := congrFun (congrFun hsym i) j
  simp only [Matrix.conjTranspose_apply, star_trivial, maskedLayerMatrix_apply, hij]
  ring

/-- Exponential Euclidean norm decay for `X_{k,ℓ} 1` in a masked temporal multiplex network
`A_n = α D_n Ã D_n` with `W_m = A_{m+1} - A_m` undergoing arbitrary mixed single-edge downdates
(`1 ↦ 0`) and updates (`0 ↦ 1`), proved via entrywise domination by `A_full = α Ã`. -/
theorem maskedBlockProductChain_mulVec_one_euclidNorm_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj]
    {Atilde : Matrix ι ι ℝ} {d : ℕ → ι → ℝ} {idx : ℕ → ι}
    {cα α cmax : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (hcmax : 0 ≤ cmax)
    (hsym : Atilde.IsSymm)
    (hdiag : ∀ u : ι, Atilde u u = 0)
    (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → Atilde u v = 0)
    (hnonneg : ∀ u v : ι, 0 ≤ Atilde u v)
    (hle1 : ∀ u v : ι, Atilde u v ≤ 1)
    (hd : ∀ n (u : ι), d n u = 0 ∨ d n u = 1)
    (hAf_spec : ∀ k : ι,
      (maskedLayerMatrix_isHermitian α 1 hsym).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_spec : ∀ n (k : ι),
      (maskedLayerMatrix_isHermitian α (d n) hsym).eigenvalues k ∈ Set.Icc (-cα) cα)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    {k ℓ : ℕ} (hkl : k < ℓ)
    (htrans : ∀ m ∈ Finset.Ico k ℓ,
      ((d m (idx m) = 1 ∧ d (m + 1) (idx m) = 0) ∨
        (d m (idx m) = 0 ∧ d (m + 1) (idx m) = 1)) ∧
      ∀ u : ι, u ≠ idx m → d (m + 1) u = d m u)
    (hreach : ∀ m ∈ Finset.Ico k (ℓ - 1), G.Reachable (idx m) (idx (m + 1)))
    (hkatz : ∀ i : ι, |katzCentrality (maskedLayerMatrix α (d ℓ) Atilde) i| ≤ cmax) :
    euclidNorm (blockProductChain
        (fun n ↦ maskedLayerMatrix α (d n) Atilde)
        (fun m ↦ layerDiffMatrix (fun n ↦ maskedLayerMatrix α (d n) Atilde) m) k ℓ *ᵥ 1) ≤
      blockDecayPrefactor cα α gmax k ℓ cmax * (decayRate cα) ^
        (∑ m ∈ Finset.Ico k (ℓ - 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
  let Afull := maskedLayerMatrix α 1 Atilde
  let A : ℕ → Matrix ι ι ℝ := fun n ↦ maskedLayerMatrix α (d n) Atilde
  let W : ℕ → Matrix ι ι ℝ := fun m ↦ layerDiffMatrix A m
  let B : ℕ → Matrix ι ι ℝ := fun m ↦ if d m (idx m) = 1 then A m else A (m + 1)
  let s : ℕ → ℝ := fun m ↦ if d m (idx m) = 1 then (-1 : ℝ) else 1
  have hA_herm : ∀ n, (A n).IsHermitian := fun n ↦ maskedLayerMatrix_isHermitian α (d n) hsym
  have hAf_herm : Afull.IsHermitian := maskedLayerMatrix_isHermitian α 1 hsym
  have hd_bounds : ∀ n (u : ι), 0 ≤ d n u ∧ d n u ≤ 1 := fun n u ↦ by
    rcases hd n u with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  have hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0 := fun n u v huv hnadj ↦ by
    simp [A, maskedLayerMatrix_apply, hsupp u v huv hnadj]
  have hAf_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → Afull u v = 0 := fun u v huv hnadj ↦ by
    simp [Afull, maskedLayerMatrix_apply, hsupp u v huv hnadj]
  have hA_diag : ∀ n (u : ι), A n u u = 0 := fun n u ↦ by
    simp [A, maskedLayerMatrix_apply, hdiag u]
  have hA_nonneg : ∀ n (u w : ι), 0 ≤ A n u w := fun n u w ↦ by
    have hdu := (hd_bounds n u).1; have hdw := (hd_bounds n w).1
    have hat := hnonneg u w
    simp only [A, maskedLayerMatrix_apply]; positivity
  have hA_le : ∀ n (u w : ι), A n u w ≤ Afull u w := fun n u w ↦ by
    have hdu := hd_bounds n u; have hdw := hd_bounds n w
    have hat := hnonneg u w
    simp only [A, Afull, maskedLayerMatrix_apply, Pi.one_apply, one_mul, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ hα
    have h1 : d n u * Atilde u w ≤ 1 * Atilde u w := mul_le_mul_of_nonneg_right hdu.2 hat
    have h2 : d n u * Atilde u w * d n w ≤ (d n u * Atilde u w) * 1 :=
      mul_le_mul_of_nonneg_left hdw.2 (mul_nonneg hdu.1 hat)
    linarith
  have hA_entry : ∀ n (u v : ι), |A n u v| ≤ α := fun n u v ↦ by
    rw [abs_of_nonneg (hA_nonneg n u v)]
    refine le_trans (hA_le n u v) ?_
    simp only [Afull, maskedLayerMatrix_apply, Pi.one_apply, one_mul, mul_one]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hle1 u v) hα
  have hB_diag : ∀ n (u : ι), B n u u = 0 := fun n u ↦ by
    dsimp [B]; split_ifs <;> exact hA_diag _ u
  have hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0 := fun n u v huv hnadj ↦ by
    dsimp [B]; split_ifs <;> exact hA_supp _ u v huv hnadj
  have hB_entry : ∀ n (u v : ι), |B n u v| ≤ α := fun n u v ↦ by
    dsimp [B]; split_ifs <;> exact hA_entry _ u v
  have hB_nonneg : ∀ n (u w : ι), 0 ≤ B n u w := fun n u w ↦ by
    dsimp [B]; split_ifs <;> exact hA_nonneg _ u w
  have hB_le : ∀ n (u w : ι), B n u w ≤ Afull u w := fun n u w ↦ by
    dsimp [B]; split_ifs <;> exact hA_le _ u w
  have hs_bound : ∀ n, |s n| ≤ 1 := fun n ↦ by dsimp [s]; split_ifs <;> norm_num
  have hW : ∀ m ∈ Finset.Ico k ℓ, W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m) := by
    intro m hm
    rcases htrans m hm with ⟨hstep, hother⟩
    dsimp [W, A, B, s]; rw [layerDiffMatrix_def]
    rcases hstep with ⟨hm1, hm0⟩ | ⟨hm0, hm1⟩
    · simp only [hm1, ↓reduceIte]
      exact maskedLayerMatrix_downdate_eq α hsym hdiag (idx m) hm1 hm0 hother
    · have hne : d m (idx m) ≠ 1 := by rw [hm0]; norm_num
      simp only [hne, ↓reduceIte]
      exact maskedLayerMatrix_update_eq α hsym hdiag (idx m) hm0 hm1 hother
  exact blockProductChain_mulVec_one_euclidNorm_le_of_nonneg_le hc0 hc1 hα hcmax hA_herm
    hA_spec hA_supp hAf_herm hAf_spec hAf_supp hA_nonneg hA_le hB_diag hB_supp hB_entry
    hB_nonneg hB_le hs_bound hdeg hkl hW hreach hkatz

/-- Exponential Euclidean norm decay directly on the `(k, ℓ)` block (`k < ℓ`) of `K(M_L)` for a
masked temporal multiplex network `A_n = α D_n Ã D_n` with `W_m = A_{m+1} - A_m` undergoing mixed
single-edge downdates and updates. -/
theorem maskedSupraMatrix_resolvent_blockEntry_mulVec_one_euclidNorm_le
    {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj]
    {Atilde : Matrix ι ι ℝ} {d : ℕ → ι → ℝ} {idx : ℕ → ι}
    {cα α cmax : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (hcmax : 0 ≤ cmax)
    (hsym : Atilde.IsSymm)
    (hdiag : ∀ u : ι, Atilde u u = 0)
    (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → Atilde u v = 0)
    (hnonneg : ∀ u v : ι, 0 ≤ Atilde u v)
    (hle1 : ∀ u v : ι, Atilde u v ≤ 1)
    (hd : ∀ n (u : ι), d n u = 0 ∨ d n u = 1)
    (hAf_spec : ∀ i : ι,
      (maskedLayerMatrix_isHermitian α 1 hsym).eigenvalues i ∈ Set.Icc (-cα) cα)
    (hA_spec : ∀ n (i : ι),
      (maskedLayerMatrix_isHermitian α (d n) hsym).eigenvalues i ∈ Set.Icc (-cα) cα)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    {k ℓ : Fin L} (hkl : k < ℓ)
    (htrans : ∀ m ∈ Finset.Ico k.1 ℓ.1,
      ((d m (idx m) = 1 ∧ d (m + 1) (idx m) = 0) ∨
        (d m (idx m) = 0 ∧ d (m + 1) (idx m) = 1)) ∧
      ∀ u : ι, u ≠ idx m → d (m + 1) u = d m u)
    (hreach : ∀ m ∈ Finset.Ico k.1 (ℓ.1 - 1), G.Reachable (idx m) (idx (m + 1)))
    (hkatz : ∀ i : ι, |katzCentrality (maskedLayerMatrix α (d ℓ.1) Atilde) i| ≤ cmax) :
    euclidNorm
        (blockEntry
          (resolvent
            (failureAwareSupraMatrix
              (fun m : Fin L ↦ maskedLayerMatrix α (d m.1) Atilde)
              (fun m : Fin L ↦
                layerDiffMatrix (fun n ↦ maskedLayerMatrix α (d n) Atilde) m.1)))
          k ℓ *ᵥ 1) ≤
      blockDecayPrefactor cα α gmax k.1 ℓ.1 cmax * (decayRate cα) ^
        (∑ m ∈ Finset.Ico k.1 (ℓ.1 - 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
  have hunit : ∀ m : Fin L, IsUnit (1 - maskedLayerMatrix α (d m.1) Atilde) := fun m ↦
    resolvent_isUnit_of_eigenvalues_Icc (maskedLayerMatrix_isHermitian α (d m.1) hsym) hc1
      (hA_spec m.1)
  rw [blockEntry_resolvent_failureAwareSupraMatrix_eq_blockProductChain
    (A := fun n ↦ maskedLayerMatrix α (d n) Atilde)
    (layerDiffMatrix (fun n ↦ maskedLayerMatrix α (d n) Atilde)) hunit (le_of_lt hkl)]
  exact maskedBlockProductChain_mulVec_one_euclidNorm_le hc0 hc1 hα hcmax hsym hdiag hsupp
    hnonneg hle1 hd hAf_spec hA_spec hdeg hkl htrans hreach hkatz

end MultiEventAndMaskedDecay

section FourLayerExample

/-- When `A_{k+1} = A_k + W_k`, `X_{k, k+1} = K(A_{k+1}) - K(A_k)`. -/
theorem blockProductChain_two_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A W : ℕ → Matrix ι ι ℝ} {k : ℕ}
    (hstep : A (k + 1) = A k + W k)
    (hk : IsUnit (1 - A k)) (hk1 : IsUnit (1 - A (k + 1))) :
    blockProductChain A W k (k + 1) = resolvent (A (k + 1)) - resolvent (A k) := by
  rw [blockProductChain_def, show k + 1 - k = 1 by omega, List.range'_succ, List.range'_zero,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hstep]
  exact resolvent_mul_sub_mul_resolvent hk (hstep ▸ hk1)

/-- Block action formula `X_{0,2} 1 = K(A_0) W_0 (K(A_2) 1 - K(A_1) 1)`. -/
theorem blockProductChain_zero_two_mulVec_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A W : ℕ → Matrix ι ι ℝ} (hstep1 : A 2 = A 1 + W 1)
    (h1 : IsUnit (1 - A 1)) (h2 : IsUnit (1 - A 2)) :
    blockProductChain A W 0 2 *ᵥ 1 =
      (resolvent (A 0) * W 0) *ᵥ (katzCentrality (A 2) - katzCentrality (A 1)) := by
  rw [blockProductChain_succ_left A W (by omega : 0 < 2),
    blockProductChain_two_eq hstep1 h1 h2, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    katzCentrality_def, katzCentrality_def]

/-- Block action formula `X_{1,3} 1 = K(A_1) W_1 (K(A_3) 1 - K(A_2) 1)`. -/
theorem blockProductChain_one_three_mulVec_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A W : ℕ → Matrix ι ι ℝ} (hstep2 : A 3 = A 2 + W 2)
    (h2 : IsUnit (1 - A 2)) (h3 : IsUnit (1 - A 3)) :
    blockProductChain A W 1 3 *ᵥ 1 =
      (resolvent (A 1) * W 1) *ᵥ (katzCentrality (A 3) - katzCentrality (A 2)) := by
  rw [blockProductChain_succ_left A W (by omega : 1 < 3),
    blockProductChain_two_eq hstep2 h2 h3, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    katzCentrality_def, katzCentrality_def]

/-- Block action formula `X_{0,3} 1 = (K(A_1) - K(A_0)) W_1 (K(A_3) 1 - K(A_2) 1)`. -/
theorem blockProductChain_zero_three_mulVec_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A W : ℕ → Matrix ι ι ℝ} (hstep0 : A 1 = A 0 + W 0) (hstep2 : A 3 = A 2 + W 2)
    (h0 : IsUnit (1 - A 0)) (h1 : IsUnit (1 - A 1))
    (h2 : IsUnit (1 - A 2)) (h3 : IsUnit (1 - A 3)) :
    blockProductChain A W 0 3 *ᵥ 1 =
      ((resolvent (A 1) - resolvent (A 0)) * W 1) *ᵥ
        (katzCentrality (A 3) - katzCentrality (A 2)) := by
  have h01 : resolvent (A 0) * W 0 * resolvent (A 1) = resolvent (A 1) - resolvent (A 0) := by
    rw [hstep0]; exact resolvent_mul_sub_mul_resolvent h0 (hstep0 ▸ h1)
  calc blockProductChain A W 0 3 *ᵥ 1
      = (resolvent (A 0) * W 0 * (resolvent (A 1) * W 1 *
          (resolvent (A 3) - resolvent (A 2)))) *ᵥ 1 := by
        rw [blockProductChain_succ_left A W (by omega : 0 < 3),
          blockProductChain_succ_left A W (by omega : 1 < 3),
          blockProductChain_two_eq (k := 2) hstep2 h2 h3]
    _ = ((resolvent (A 1) - resolvent (A 0)) * W 1) *ᵥ
          ((resolvent (A 3) - resolvent (A 2)) *ᵥ 1) := by
        have hassoc :
            resolvent (A 0) * W 0 * (resolvent (A 1) * W 1 *
                (resolvent (A 3) - resolvent (A 2))) =
              ((resolvent (A 0) * W 0 * resolvent (A 1)) * W 1) *
                (resolvent (A 3) - resolvent (A 2)) := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, h01, ← Matrix.mulVec_mulVec]
    _ = ((resolvent (A 1) - resolvent (A 0)) * W 1) *ᵥ
          (katzCentrality (A 3) - katzCentrality (A 2)) := by
        rw [Matrix.sub_mulVec, katzCentrality_def, katzCentrality_def]

/-- Four-layer decay bound for `‖X_{0,2} 1‖₂` under single-edge removals
`W_m = -(e_{i_m} a_{i_m}ᵀ + a_{i_m} e_{i_m}ᵀ)`. -/
theorem fourLayer_block_zero_two_decay
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A W : ℕ → Matrix ι ι ℝ} {idx : ℕ → ι}
    {cα α cmax2 : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (hcmax2 : 0 ≤ cmax2)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_diag : ∀ n (u : ι), A n u u = 0)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hA_entry : ∀ n (u v : ι), |A n u v| ≤ α)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    (hW : ∀ m ∈ Finset.Ico 0 2, W m = singleEdgeRankTwoUpdate (-1) (A m) (idx m))
    (hreach01 : G.Reachable (idx 0) (idx 1))
    (hkatz2 : ∀ i : ι, |katzCentrality (A 2) i| ≤ cmax2) :
    euclidNorm (blockProductChain A W 0 2 *ᵥ 1) ≤
      blockDecayPrefactor cα α gmax 0 2 cmax2 *
        (decayRate cα) ^ ((G.dist (idx 0) (idx 1) : ℤ) - 1) := by
  have hIco : Finset.Ico 0 1 = {0} := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [← Finset.sum_singleton (f := fun m ↦ (G.dist (idx m) (idx (m + 1)) : ℤ) - 1), ← hIco]
  exact blockProductChain_mulVec_one_euclidNorm_le (B := A) (s := fun _ ↦ -1)
    hc0 hc1 hα hcmax2 hA_herm hA_spec hA_supp hA_diag hA_supp hA_entry (fun _ ↦ by norm_num)
    hdeg (by omega : 0 < 2) hW (fun _ _ ↦ Or.inr rfl)
    (fun m hm ↦ by
      have hm0 : m = 0 := by simp only [Finset.mem_Ico] at hm; omega
      subst hm0; exact hreach01)
    hkatz2

/-- Four-layer decay bound for `‖X_{1,3} 1‖₂` under single-edge removals
`W_m = -(e_{i_m} a_{i_m}ᵀ + a_{i_m} e_{i_m}ᵀ)`. -/
theorem fourLayer_block_one_three_decay
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A W : ℕ → Matrix ι ι ℝ} {idx : ℕ → ι}
    {cα α cmax3 : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (hcmax3 : 0 ≤ cmax3)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_diag : ∀ n (u : ι), A n u u = 0)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hA_entry : ∀ n (u v : ι), |A n u v| ≤ α)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    (hW : ∀ m ∈ Finset.Ico 1 3, W m = singleEdgeRankTwoUpdate (-1) (A m) (idx m))
    (hreach12 : G.Reachable (idx 1) (idx 2))
    (hkatz3 : ∀ i : ι, |katzCentrality (A 3) i| ≤ cmax3) :
    euclidNorm (blockProductChain A W 1 3 *ᵥ 1) ≤
      blockDecayPrefactor cα α gmax 1 3 cmax3 *
        (decayRate cα) ^ ((G.dist (idx 1) (idx 2) : ℤ) - 1) := by
  have hIco : Finset.Ico 1 2 = {1} := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [← Finset.sum_singleton (f := fun m ↦ (G.dist (idx m) (idx (m + 1)) : ℤ) - 1), ← hIco]
  exact blockProductChain_mulVec_one_euclidNorm_le (B := A) (s := fun _ ↦ -1)
    hc0 hc1 hα hcmax3 hA_herm hA_spec hA_supp hA_diag hA_supp hA_entry (fun _ ↦ by norm_num)
    hdeg (by omega : 1 < 3) hW (fun _ _ ↦ Or.inr rfl)
    (fun m hm ↦ by
      have hm1 : m = 1 := by simp only [Finset.mem_Ico] at hm; omega
      subst hm1; exact hreach12)
    hkatz3

/-- Four-layer additive exponent decay bound for `‖X_{0,3} 1‖₂` under single-edge removals
`W_m = -(e_{i_m} a_{i_m}ᵀ + a_{i_m} e_{i_m}ᵀ)`. -/
theorem fourLayer_block_zero_three_decay
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A W : ℕ → Matrix ι ι ℝ} {idx : ℕ → ι}
    {cα α cmax3 : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (hcmax3 : 0 ≤ cmax3)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_diag : ∀ n (u : ι), A n u u = 0)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hA_entry : ∀ n (u v : ι), |A n u v| ≤ α)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    (hW : ∀ m ∈ Finset.Ico 0 3, W m = singleEdgeRankTwoUpdate (-1) (A m) (idx m))
    (hreach01 : G.Reachable (idx 0) (idx 1))
    (hreach12 : G.Reachable (idx 1) (idx 2))
    (hkatz3 : ∀ i : ι, |katzCentrality (A 3) i| ≤ cmax3) :
    euclidNorm (blockProductChain A W 0 3 *ᵥ 1) ≤
      blockDecayPrefactor cα α gmax 0 3 cmax3 *
        (decayRate cα) ^
          (((G.dist (idx 0) (idx 1) : ℤ) - 1) + ((G.dist (idx 1) (idx 2) : ℤ) - 1)) := by
  have hIco : Finset.Ico 0 2 = {0, 1} := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [← Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)
    (f := fun m ↦ (G.dist (idx m) (idx (m + 1)) : ℤ) - 1), ← hIco]
  exact blockProductChain_mulVec_one_euclidNorm_le (B := A) (s := fun _ ↦ -1)
    hc0 hc1 hα hcmax3 hA_herm hA_spec hA_supp hA_diag hA_supp hA_entry (fun _ ↦ by norm_num)
    hdeg (by omega : 0 < 3) hW (fun _ _ ↦ Or.inr rfl)
    (fun m hm ↦ by
      have hm_lt : m < 2 := (Finset.mem_Ico.mp hm).2
      interval_cases m
      · exact hreach01
      · exact hreach12)
    hkatz3

/-- Combined four-layer supra-adjacency resolvent decay bounds for `K(M_4)` blocks `(0, 2)`,
`(1, 3)`, and `(0, 3)` under single-edge removals `W_m = -(e_{i_m} a_{i_m}ᵀ + a_{i_m} e_{i_m}ᵀ)`. -/
theorem fourBlockSystem_resolvent_decay
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A W : ℕ → Matrix ι ι ℝ} {idx : ℕ → ι}
    {cα α cmax2 cmax3 : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α)
    (hcmax2 : 0 ≤ cmax2) (hcmax3 : 0 ≤ cmax3)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_diag : ∀ n (u : ι), A n u u = 0)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hA_entry : ∀ n (u v : ι), |A n u v| ≤ α)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    (hW : ∀ m ∈ Finset.Ico 0 3, W m = singleEdgeRankTwoUpdate (-1) (A m) (idx m))
    (hreach01 : G.Reachable (idx 0) (idx 1))
    (hreach12 : G.Reachable (idx 1) (idx 2))
    (hkatz2 : ∀ i : ι, |katzCentrality (A 2) i| ≤ cmax2)
    (hkatz3 : ∀ i : ι, |katzCentrality (A 3) i| ≤ cmax3) :
    let M4 := failureAwareSupraMatrix (fun m : Fin 4 ↦ A m.1) (fun m : Fin 4 ↦ W m.1)
    euclidNorm (blockEntry (resolvent M4) 0 2 *ᵥ 1) ≤
        blockDecayPrefactor cα α gmax 0 2 cmax2 *
          (decayRate cα) ^ ((G.dist (idx 0) (idx 1) : ℤ) - 1) ∧
      euclidNorm (blockEntry (resolvent M4) 1 3 *ᵥ 1) ≤
        blockDecayPrefactor cα α gmax 1 3 cmax3 *
          (decayRate cα) ^ ((G.dist (idx 1) (idx 2) : ℤ) - 1) ∧
      euclidNorm (blockEntry (resolvent M4) 0 3 *ᵥ 1) ≤
        blockDecayPrefactor cα α gmax 0 3 cmax3 *
          (decayRate cα) ^
            (((G.dist (idx 0) (idx 1) : ℤ) - 1) + ((G.dist (idx 1) (idx 2) : ℤ) - 1)) := by
  intro M4
  have hunit : ∀ m : Fin 4, IsUnit (1 - A m.1) := fun m ↦
    resolvent_isUnit_of_eigenvalues_Icc (hA_herm m.1) hc1 (hA_spec m.1)
  have hW02 : ∀ m ∈ Finset.Ico 0 2, W m = singleEdgeRankTwoUpdate (-1) (A m) (idx m) :=
    fun m hm ↦ hW m (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1,
      by have := (Finset.mem_Ico.mp hm).2; omega⟩)
  have hW13 : ∀ m ∈ Finset.Ico 1 3, W m = singleEdgeRankTwoUpdate (-1) (A m) (idx m) :=
    fun m hm ↦ hW m (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hm).1; omega,
      (Finset.mem_Ico.mp hm).2⟩)
  refine ⟨?_, ?_, ?_⟩
  · dsimp [M4]
    rw [blockEntry_resolvent_failureAwareSupraMatrix_eq_blockProductChain W hunit
      (by decide : (0 : Fin 4) ≤ 2)]
    exact fourLayer_block_zero_two_decay hc0 hc1 hα hcmax2 hA_herm hA_spec hA_diag hA_supp
      hA_entry hdeg hW02 hreach01 hkatz2
  · dsimp [M4]
    rw [blockEntry_resolvent_failureAwareSupraMatrix_eq_blockProductChain W hunit
      (by decide : (1 : Fin 4) ≤ 3)]
    exact fourLayer_block_one_three_decay hc0 hc1 hα hcmax3 hA_herm hA_spec hA_diag hA_supp
      hA_entry hdeg hW13 hreach12 hkatz3
  · dsimp [M4]
    rw [blockEntry_resolvent_failureAwareSupraMatrix_eq_blockProductChain W hunit
      (by decide : (0 : Fin 4) ≤ 3)]
    exact fourLayer_block_zero_three_decay hc0 hc1 hα hcmax3 hA_herm hA_spec hA_diag hA_supp
      hA_entry hdeg hW hreach01 hreach12 hkatz3

/-- Non-vacuity witness for `fourLayer_block_zero_three_decay` on the non-regular 3-vertex path
graph `P_3` with `c_α = 1 / 2`, `α = 1 / 3`, and `g_max = 2` (so `α g_max = 2 / 3 > c_α`),
removing edges `0, 2, 1` in order (`d_0 = [1, 1, 1]`, `d_1 = [0, 1, 1]`, `d_2 = [0, 1, 0]`,
`d_3 = [0, 0, 0]`). -/
theorem nonvacuity_fourLayer_block_zero_three_decay :
    let P3 : SimpleGraph (Fin 3) := {
      Adj := fun i j ↦ (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
    let d : ℕ → Fin 3 → ℝ := fun
      | 0 => ![1, 1, 1]
      | 1 => ![0, 1, 1]
      | 2 => ![0, 1, 0]
      | _ => ![0, 0, 0]
    let A : ℕ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun n ↦ maskedLayerMatrix (1 / 3) (d n) (P3.adjMatrix ℝ)
    let idx : ℕ → Fin 3 := fun
      | 0 => 0
      | 1 => 2
      | _ => 1
    let W : ℕ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun m ↦ singleEdgeRankTwoUpdate (-1) (A m) (idx m)
    (∀ m ∈ Finset.Ico 0 3, W m = layerDiffMatrix A m) ∧
    ((1 / 2 : ℝ) < (1 / 3 : ℝ) * (2 : ℕ)) ∧
    P3.dist (idx 0) (idx 1) = 2 ∧
    P3.dist (idx 1) (idx 2) = 1 ∧
    euclidNorm (blockProductChain A W 0 3 *ᵥ 1) ≤
      blockDecayPrefactor (1 / 2) (1 / 3) 2 0 3 1 *
        (decayRate (1 / 2)) ^
          (((P3.dist (idx 0) (idx 1) : ℤ) - 1) + ((P3.dist (idx 1) (idx 2) : ℤ) - 1)) := by
  intro P3 d A idx W
  have hsym : (P3.adjMatrix ℝ).IsSymm := P3.isSymm_adjMatrix
  have hdiag : ∀ u : Fin 3, P3.adjMatrix ℝ u u = 0 := fun u ↦ by
    simp [SimpleGraph.adjMatrix_apply]
  have hd_bin : ∀ n (i : Fin 3), d n i = 0 ∨ d n i = 1 := fun n i ↦ by
    rcases n with _ | _ | _ | _ <;> fin_cases i <;> simp [d]
  have hd_sq : ∀ n (i : Fin 3), d n i ^ 2 ≤ 1 := fun n i ↦ by
    rcases hd_bin n i with h | h <;> rw [h] <;> norm_num
  have hA_herm : ∀ n, (A n).IsHermitian :=
    fun n ↦ maskedLayerMatrix_isHermitian (1 / 3) (d n) hsym
  have hA_norm_sq : ∀ n (v : Fin 3 → ℝ),
      ∑ i : Fin 3, (A n *ᵥ v) i ^ 2 ≤ (1 / 4 : ℝ) * ∑ i : Fin 3, v i ^ 2 := by
    intro n v
    have h00 : ¬P3.Adj 0 0 := P3.loopless.irrefl 0
    have h11 : ¬P3.Adj 1 1 := P3.loopless.irrefl 1
    have h22 : ¬P3.Adj 2 2 := P3.loopless.irrefl 2
    have h01 : P3.Adj 0 1 := by simp [P3]
    have h10 : P3.Adj 1 0 := h01.symm
    have h12 : P3.Adj 1 2 := by simp [P3]
    have h21 : P3.Adj 2 1 := h12.symm
    have h02 : ¬P3.Adj 0 2 := by simp [P3]
    have h20 : ¬P3.Adj 2 0 := by simp [P3]
    have hrow0 : (A n *ᵥ v) 0 = (1 / 3 : ℝ) * (d n 0 * d n 1 * v 1) := by
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, maskedLayerMatrix_apply,
        SimpleGraph.adjMatrix_apply, h00, h01, h02, ↓reduceIte]
      ring
    have hrow1 : (A n *ᵥ v) 1 =
        (1 / 3 : ℝ) * (d n 1 * d n 0 * v 0 + d n 1 * d n 2 * v 2) := by
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, maskedLayerMatrix_apply,
        SimpleGraph.adjMatrix_apply, h10, h11, h12, ↓reduceIte]
      ring
    have hrow2 : (A n *ᵥ v) 2 = (1 / 3 : ℝ) * (d n 2 * d n 1 * v 1) := by
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, maskedLayerMatrix_apply,
        SimpleGraph.adjMatrix_apply, h20, h21, h22, ↓reduceIte]
      ring
    have hprod_sq : ∀ a b x : ℝ, a ^ 2 ≤ 1 → b ^ 2 ≤ 1 → (a * b * x) ^ 2 ≤ x ^ 2 := by
      intro a b x ha hb
      have hab : a ^ 2 * b ^ 2 ≤ 1 := by
        simpa only [one_mul] using mul_le_mul ha hb (sq_nonneg b) zero_le_one
      calc (a * b * x) ^ 2 = (a ^ 2 * b ^ 2) * x ^ 2 := by ring
        _ ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right hab (sq_nonneg x)
        _ = x ^ 2 := one_mul _
    have hd0 := hd_sq n 0; have hd1 := hd_sq n 1; have hd2 := hd_sq n 2
    have hsq0 : (A n *ᵥ v) 0 ^ 2 ≤ (1 / 9 : ℝ) * v 1 ^ 2 := by
      rw [hrow0, mul_pow, show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
      exact mul_le_mul_of_nonneg_left (hprod_sq _ _ _ hd0 hd1) (by norm_num)
    have hsq2 : (A n *ᵥ v) 2 ^ 2 ≤ (1 / 9 : ℝ) * v 1 ^ 2 := by
      rw [hrow2, mul_pow, show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
      exact mul_le_mul_of_nonneg_left (hprod_sq _ _ _ hd2 hd1) (by norm_num)
    have hsq1 : (A n *ᵥ v) 1 ^ 2 ≤ (2 / 9 : ℝ) * (v 0 ^ 2 + v 2 ^ 2) := by
      have hcs : (d n 1 * d n 0 * v 0 + d n 1 * d n 2 * v 2) ^ 2 ≤
          2 * ((d n 1 * d n 0 * v 0) ^ 2 + (d n 1 * d n 2 * v 2) ^ 2) := by
        nlinarith only [sq_nonneg (d n 1 * d n 0 * v 0 - d n 1 * d n 2 * v 2)]
      have hterm0 : (d n 1 * d n 0 * v 0) ^ 2 ≤ v 0 ^ 2 := hprod_sq _ _ _ hd1 hd0
      have hterm2 : (d n 1 * d n 2 * v 2) ^ 2 ≤ v 2 ^ 2 := hprod_sq _ _ _ hd1 hd2
      rw [hrow1, mul_pow, show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
      linarith only [hcs, hterm0, hterm2]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have h29 : (1 / 9 : ℝ) * v 1 ^ 2 + (2 / 9) * (v 0 ^ 2 + v 2 ^ 2) + (1 / 9) * v 1 ^ 2 =
        (2 / 9) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by ring
    have hv_sum : 0 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
    linarith only [hsq0, hsq1, hsq2, h29, hv_sum]
  have hA_spec : ∀ n (k : Fin 3), (hA_herm n).eigenvalues k ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro n k
    set v : Fin 3 → ℝ := ((hA_herm n).eigenvectorBasis k).ofLp
    have hv_eq : A n *ᵥ v = (hA_herm n).eigenvalues k • v :=
      (hA_herm n).mulVec_eigenvectorBasis k
    have hnorm : ‖(hA_herm n).eigenvectorBasis k‖ = 1 :=
      (hA_herm n).eigenvectorBasis.orthonormal.1 k
    have hsum1 : ∑ i : Fin 3, v i ^ 2 = 1 := by
      have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hnorm
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
      simpa [v, Real.norm_eq_abs, sq_abs] using hsq
    have hbound := hA_norm_sq n v
    rw [hv_eq, hsum1, mul_one] at hbound
    have hmul : ∑ i : Fin 3, ((hA_herm n).eigenvalues k • v) i ^ 2 =
        (hA_herm n).eigenvalues k ^ 2 * ∑ i : Fin 3, v i ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    rw [hmul, hsum1, mul_one] at hbound
    rw [Set.mem_Icc]; constructor <;> nlinarith only [hbound]
  have hA_diag : ∀ n (u : Fin 3), A n u u = 0 := fun n u ↦ by
    simp [A, maskedLayerMatrix_apply]
  have hA_supp : ∀ n (u v : Fin 3), u ≠ v → ¬P3.Adj u v → A n u v = 0 :=
    fun n u v huv hnadj ↦ by
      simp [A, maskedLayerMatrix_apply, SimpleGraph.adjMatrix_apply, hnadj]
  have hA_entry : ∀ n (u v : Fin 3), |A n u v| ≤ 1 / 3 := fun n u v ↦ by
    have hd_nonneg : ∀ x : Fin 3, 0 ≤ d n x ∧ d n x ≤ 1 := fun x ↦ by
      rcases hd_bin n x with h | h <;> rw [h] <;> norm_num
    simp only [A, maskedLayerMatrix_apply, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp only [mul_one, mul_zero]
    · rw [abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hd_nonneg u).1 (hd_nonneg v).1))]
      nlinarith only [(hd_nonneg u).2, (hd_nonneg v).2, (hd_nonneg u).1, (hd_nonneg v).1]
    · norm_num
  have hdeg : ∀ v : Fin 3, (P3.neighborFinset v).card ≤ 2 := fun v ↦ by
    have hsub : P3.neighborFinset v ⊆ Finset.univ.erase v := fun u hu ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact Finset.mem_erase.mpr ⟨(P3.ne_of_adj hu).symm, Finset.mem_univ u⟩
    calc (P3.neighborFinset v).card
        ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
  have hW_diff : ∀ m ∈ Finset.Ico 0 3, W m = layerDiffMatrix A m := by
    intro m hm
    have hm_lt : m < 3 := (Finset.mem_Ico.mp hm).2
    dsimp [W]; rw [layerDiffMatrix_def]
    interval_cases m <;> symm <;> refine maskedLayerMatrix_downdate_eq (1 / 3) hsym hdiag _
      (by simp [d, idx]) (by simp [d, idx]) (fun u hu ↦ ?_)
    all_goals fin_cases u <;> simp_all [d, idx]
  have hadj01 : P3.Adj 0 1 := by simp [P3]
  have hadj12 : P3.Adj 1 2 := by simp [P3]
  have hreach01 : P3.Reachable (idx 0) (idx 1) := by
    simpa [idx] using hadj01.reachable.trans hadj12.reachable
  have hreach12 : P3.Reachable (idx 1) (idx 2) := by
    simpa [idx] using hadj12.symm.reachable
  have hdist02 : P3.dist (idx 0) (idx 1) = 2 := by
    change P3.dist 0 2 = 2
    let hw : P3.Walk 0 2 := SimpleGraph.Walk.cons hadj01 (SimpleGraph.Walk.cons hadj12 .nil)
    have hle : P3.dist 0 2 ≤ 2 := (P3.dist_le hw).trans_eq rfl
    have hne0 : P3.dist 0 2 ≠ 0 := by
      intro h0
      rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with h_eq | h_nr
      · exact absurd h_eq (by decide)
      · exact h_nr hreach01
    have hne1 : P3.dist 0 2 ≠ 1 := by
      intro h1
      have hadj := SimpleGraph.dist_eq_one_iff_adj.mp h1
      simp [P3] at hadj
    omega
  have hdist21 : P3.dist (idx 1) (idx 2) = 1 := by
    change P3.dist 2 1 = 1
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj12.symm
  have hkatz3 : ∀ i : Fin 3, |katzCentrality (A 3) i| ≤ 1 := fun i ↦ by
    have hA3 : A 3 = 0 := by
      ext u v; fin_cases u <;> simp [A, maskedLayerMatrix_apply, d]
    rw [hA3, katzCentrality_def, resolvent_def, sub_zero, inv_one, Matrix.one_mulVec]
    norm_num
  refine ⟨hW_diff, by norm_num, hdist02, hdist21, ?_⟩
  exact fourLayer_block_zero_three_decay (cα := 1 / 2) (α := 1 / 3) (cmax3 := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hA_herm hA_spec hA_diag hA_supp hA_entry hdeg (fun _ _ ↦ rfl) hreach01 hreach12 hkatz3

end FourLayerExample

end Papers.arxiv_2609_24638

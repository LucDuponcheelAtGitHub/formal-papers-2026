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

public import Papers.arxiv_2609_24638.BlockInverse
public import Papers.arxiv_2609_24638.BlockTruncation
public import Papers.arxiv_2609_24638.Defs
public import Papers.arxiv_2609_24638.EntryDecay
public import Papers.arxiv_2609_24638.ResolventDecay

/-!
# Truncated Incremental Updates, Cumulated Error Bounds, and Marginal Metrics

This module builds on `BlockTruncation`, `ResolventDecay`, and `EntryDecay` to formalize the
`h`-truncated incremental layer update algorithm (Algorithm 2), layer-wise truncation error bounds,
cumulated truncation error non-amplification in both Euclidean and Frobenius norms (Remark 5.3),
exact and truncated marginal centrality updates (Section 5.3), and parallel scaling efficiency
metrics (Section 6.3) from Bergermann, Gravili, Simoncini, and Stoll (*Edge-based Katz centralities
for spatio-temporal multiplex networks*, `arXiv:2609.24638v2`), verified under standard Lean
axioms.

## Main declarations

* **Section 5.2, Algorithm 2, & Remark 5.3**: `truncatedUpdateVec`, `truncBackwardBlock`,
  `algWithTruncation`, `algWithTruncation_eq_exact_of_exact_input`,
  `algWithTruncation_eq_algWithoutTruncation_of_le`,
  `blockVecEntry_exactUpdateVec_sub_truncatedUpdateVec_eq`,
  `euclidNorm_blockVecEntry_algWithTruncation_sub_exact_le`,
  `recursiveTruncatedCentrality`, `lastBlockVec_recursiveTruncatedCentrality`,
  `recursiveTruncatedCentrality_succ_eq`, `recursiveTruncatedCentrality_zero_eq_exact`,
  `recursiveTruncatedCentrality_zero_sub_exact`, `recursiveTruncatedCentrality_sub_exact_succ`,
  `euclidNorm_recursiveTruncatedCentrality_sub_exact_succ_le`,
  `euclidNorm_recursiveTruncatedCentrality_sub_exact_le`, `frobeniusNorm`,
  `frobeniusNorm_matricize_eq_euclidNorm`,
  `frobeniusNorm_recursiveTruncatedCentrality_sub_exact_le`.
* **Section 5.3**: `kme_succ_eq`, `truncatedKme`, `truncatedKme_succ_eq`, `kml_succ_of_lt`,
  `kml_succ_last`, `truncatedKml`, `truncatedKml_succ_eq`.
* **Section 6.3**: `strongScalingEfficiency`, `weakScalingEfficiency`, `slowdownFactor`,
  `strongScalingEfficiency_one`, `weakScalingEfficiency_one`, `slowdownFactor_one`.

## Source correspondence

* **Section 5.2** (`sec:truncation_strategy`, `eqn:overu`, `eq:trunc_centrality`, `alg:W_trunc`,
  `eq:cumulated_err`): `truncatedUpdateVec`, `truncBackwardBlock`, `algWithTruncation`,
  `algWithTruncation_eq_exact_of_exact_input`, `algWithTruncation_eq_algWithoutTruncation_of_le`,
  `blockVecEntry_exactUpdateVec_sub_truncatedUpdateVec_eq`,
  `euclidNorm_blockVecEntry_algWithTruncation_sub_exact_le`,
  `recursiveTruncatedCentrality`, `lastBlockVec_recursiveTruncatedCentrality`,
  `recursiveTruncatedCentrality_succ_eq`, `recursiveTruncatedCentrality_zero_eq_exact`,
  `recursiveTruncatedCentrality_zero_sub_exact`, `recursiveTruncatedCentrality_sub_exact_succ`,
  `euclidNorm_recursiveTruncatedCentrality_sub_exact_succ_le`,
  `euclidNorm_recursiveTruncatedCentrality_sub_exact_le`, `frobeniusNorm`,
  `frobeniusNorm_matricize_eq_euclidNorm`,
  `frobeniusNorm_recursiveTruncatedCentrality_sub_exact_le`.
* **Section 5.3** (`sec:marginal_update`, `eqn:nextC`): `kme_succ_eq`, `truncatedKme`,
  `truncatedKme_succ_eq`, `kml_succ_of_lt`, `kml_succ_last`, `truncatedKml`,
  `truncatedKml_succ_eq`.
* **Section 6.3** (`sec:scaling-experiments`): `strongScalingEfficiency`,
  `weakScalingEfficiency`, `slowdownFactor`, `strongScalingEfficiency_one`,
  `weakScalingEfficiency_one`, `slowdownFactor_one`.

## Formalization Notes

* None in the formalized statements of Sections 5.2, 5.3, and 6.3.
-/

public section

namespace Papers.arxiv_2609_24638

open scoped Matrix

section IncrementalUpdates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Truncated update vector retaining the `h + 1` superdiagonal blocks above the diagonal
(`L ≤ k.1 + h + 1`) and zeroing the remaining blocks. -/
noncomputable def truncatedUpdateVec (A W : ℕ → Matrix ι ι ℝ) (L h : ℕ) :
    (Fin (L + 1) × ι) → ℝ :=
  ofBlockVec fun k : Fin (L + 1) ↦
    if L ≤ k.1 + h + 1 then blockVecEntry (exactUpdateVec A W L) k else 0

lemma truncatedUpdateVec_def (A W : ℕ → Matrix ι ι ℝ) (L h : ℕ) :
    truncatedUpdateVec A W L h =
      ofBlockVec fun k : Fin (L + 1) ↦
        if L ≤ k.1 + h + 1 then blockVecEntry (exactUpdateVec A W L) k else 0 := by
  unfold truncatedUpdateVec; rfl

@[simp]
lemma blockVecEntry_truncatedUpdateVec (A W : ℕ → Matrix ι ι ℝ) (L h : ℕ) (k : Fin (L + 1)) :
    blockVecEntry (truncatedUpdateVec A W L h) k =
      if L ≤ k.1 + h + 1 then blockVecEntry (exactUpdateVec A W L) k else 0 := by
  simp [truncatedUpdateVec_def]

/-- Backward recursion block `u_{L-d}` computed during truncated layer update. -/
noncomputable def truncBackwardBlock (A W : ℕ → Matrix ι ι ℝ) (L : ℕ)
    (cLbar : (Fin L × ι) → ℝ) : ℕ → ι → ℝ
  | 0 => katzCentrality (A L)
  | 1 => if _hL : 0 < L then katzCentrality (A L) - blockVecEntry cLbar ⟨L - 1, by omega⟩ else 0
  | d + 2 =>
      (resolvent (A (L - (d + 2))) * W (L - (d + 2))) *ᵥ
        truncBackwardBlock A W L cLbar (d + 1)

private lemma truncBackwardBlock_eq_exact {A W : ℕ → Matrix ι ι ℝ} {L : ℕ}
    (hunit : ∀ m ≤ L, IsUnit (1 - A m)) (hdiff : ∀ m < L, A m + W m = A (m + 1)) :
    ∀ d ≤ L,
      truncBackwardBlock A W L (multiplexKatzVec (prefixSupraMatrix A W L)) d =
        blockVecEntry (exactUpdateVec A W L) ⟨L - d, by omega⟩
  | 0, _ => by
      simp only [truncBackwardBlock, Nat.sub_zero]
      exact (blockVecEntry_exactUpdateVec_last L hunit).symm
  | 1, hd => by
      have hL : 0 < L := by omega
      simp only [truncBackwardBlock]; split_ifs
      obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
      have hidx : (⟨L'.succ - 1, by omega⟩ : Fin (L' + 1)) = Fin.last L' := Fin.ext (by simp)
      have hlast : blockVecEntry (multiplexKatzVec (prefixSupraMatrix A W (L' + 1)))
          ⟨L'.succ - 1, by omega⟩ = katzCentrality (A L') := by
        rw [hidx, ← lastBlockVec_def]
        exact multiplexKatzVec_succ_last_eq L' (fun m hm ↦ hunit m (by omega))
      rw [hlast]; exact (blockVecEntry_exactUpdateVec_prev hL hunit hdiff).symm
  | d + 2, hd => by
      have ih := truncBackwardBlock_eq_exact hunit hdiff (d + 1) (by omega)
      simp only [truncBackwardBlock, ih]
      have hrec := blockVecEntry_exactUpdateVec_succ_left
        (A := A) (W := W) (L := L) (k := L - (d + 2)) (by omega) hunit
      rw [show (⟨L - (d + 2) + 1, by omega⟩ : Fin (L + 1)) = ⟨L - (d + 1), by omega⟩ from
        Fin.ext (by dsimp only; omega)] at hrec
      exact hrec.symm

/-- Incremental layer update with truncation parameter `h`, retaining `h + 1` blocks above the
diagonal via backward recursion. -/
noncomputable def algWithTruncation (A W : ℕ → Matrix ι ι ℝ) (L h : ℕ)
    (cLbar : (Fin L × ι) → ℝ) : (Fin (L + 1) × ι) → ℝ :=
  appendBlockVec cLbar 0 +
    ofBlockVec fun k : Fin (L + 1) ↦
      if L ≤ k.1 + h + 1 then truncBackwardBlock A W L cLbar (L - k.1) else 0

lemma algWithTruncation_def (A W : ℕ → Matrix ι ι ℝ) (L h : ℕ) (cLbar : (Fin L × ι) → ℝ) :
    algWithTruncation A W L h cLbar =
      appendBlockVec cLbar 0 +
        ofBlockVec fun k : Fin (L + 1) ↦
          if L ≤ k.1 + h + 1 then truncBackwardBlock A W L cLbar (L - k.1) else 0 := by
  unfold algWithTruncation; rfl

/-- Exact-input characterization of `algWithTruncation`: equality with
`appendBlockVec c_L 0 + truncatedUpdateVec`, agreement with `c_{L+1}` on retained blocks
`L ≤ k.1 + h + 1`, and block residual `X_{k, L} 1` on discarded blocks. -/
theorem algWithTruncation_eq_exact_of_exact_input {A W : ℕ → Matrix ι ι ℝ} (L h : ℕ)
    (hunit : ∀ m ≤ L, IsUnit (1 - A m)) (hdiff : ∀ m < L, A m + W m = A (m + 1)) :
    algWithTruncation A W L h (multiplexKatzVec (prefixSupraMatrix A W L)) =
        appendBlockVec (multiplexKatzVec (prefixSupraMatrix A W L)) 0 +
          truncatedUpdateVec A W L h ∧
      (∀ k : Fin (L + 1), L ≤ k.1 + h + 1 →
        blockVecEntry (algWithTruncation A W L h (multiplexKatzVec (prefixSupraMatrix A W L))) k =
          blockVecEntry (multiplexKatzVec (prefixSupraMatrix A W (L + 1))) k) ∧
      (∀ k : Fin (L + 1), k.1 + h + 1 < L →
        blockVecEntry (multiplexKatzVec (prefixSupraMatrix A W (L + 1)) -
          algWithTruncation A W L h (multiplexKatzVec (prefixSupraMatrix A W L))) k =
          blockEntry (resolvent (prefixSupraMatrix A W (L + 1))) k (Fin.last L) *ᵥ 1) := by
  have hmain :
      algWithTruncation A W L h (multiplexKatzVec (prefixSupraMatrix A W L)) =
        appendBlockVec (multiplexKatzVec (prefixSupraMatrix A W L)) 0 +
          truncatedUpdateVec A W L h := by
    rw [algWithTruncation_def, truncatedUpdateVec_def]; congr 1
    refine ext_blockVec fun k ↦ ?_; simp only [blockVecEntry_ofBlockVec]
    split_ifs with hk
    · rw [truncBackwardBlock_eq_exact hunit hdiff (L - k.1) (Nat.sub_le L k.1),
        show (⟨L - (L - k.1), by omega⟩ : Fin (L + 1)) = k from Fin.ext (by dsimp only; omega)]
    · rfl
  refine ⟨hmain, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hmain, multiplexKatzVec_succ_eq_append_add_exactUpdateVec L hunit,
      blockVecEntry_add, blockVecEntry_add, blockVecEntry_truncatedUpdateVec,
      ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  · have hnot : ¬ L ≤ k.1 + h + 1 := by omega
    rw [blockVecEntry_sub, hmain, multiplexKatzVec_succ_eq_append_add_exactUpdateVec L hunit,
      blockVecEntry_add, blockVecEntry_add, blockVecEntry_truncatedUpdateVec,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      add_zero, add_sub_cancel_left, blockVecEntry_exactUpdateVec]

/-- Zero truncation error whenever `L ≤ h + 1`. -/
theorem algWithTruncation_eq_algWithoutTruncation_of_le {A W : ℕ → Matrix ι ι ℝ} {L h : ℕ}
    (hle : L ≤ h + 1) (hunit : ∀ m ≤ L, IsUnit (1 - A m))
    (hdiff : ∀ m < L, A m + W m = A (m + 1)) :
    algWithTruncation A W L h (multiplexKatzVec (prefixSupraMatrix A W L)) =
      algWithoutTruncation A W L (multiplexKatzVec (prefixSupraMatrix A W L)) := by
  rw [(algWithTruncation_eq_exact_of_exact_input L h hunit hdiff).1,
    algWithoutTruncation_eq_multiplexKatzVec L hunit,
    multiplexKatzVec_succ_eq_append_add_exactUpdateVec L hunit]
  congr 1; refine ext_blockVec fun k ↦ ?_
  rw [blockVecEntry_truncatedUpdateVec, ite_eq_left_iff.mpr (fun hnot ↦ absurd (by omega) hnot)]

/-- Layer-wise truncation error identity: for every layer `k : Fin (L + 1)`, the `k`-th block
difference between `exactUpdateVec` and `truncatedUpdateVec` equals the `k`-th block difference
between the exact `(L + 1)`-layer centrality vector and the `h`-truncated update from exact
`L`-layer input. -/
theorem blockVecEntry_exactUpdateVec_sub_truncatedUpdateVec_eq {A W : ℕ → Matrix ι ι ℝ}
    (L h : ℕ) (hunit : ∀ m ≤ L, IsUnit (1 - A m)) (hdiff : ∀ m < L, A m + W m = A (m + 1))
    (k : Fin (L + 1)) :
    blockVecEntry (exactUpdateVec A W L - truncatedUpdateVec A W L h) k =
      blockVecEntry (multiplexKatzVec (prefixSupraMatrix A W (L + 1)) -
        algWithTruncation A W L h (multiplexKatzVec (prefixSupraMatrix A W L))) k := by
  rw [(algWithTruncation_eq_exact_of_exact_input L h hunit hdiff).1,
    multiplexKatzVec_succ_eq_append_add_exactUpdateVec L hunit,
    add_sub_add_left_eq_sub]

/-- Exponential decay bound on each discarded layer's truncation error (`k.1 + h + 1 < L`) when
updating from `L` to `L + 1` layers under single-edge rank-2 modifications. -/
theorem euclidNorm_blockVecEntry_algWithTruncation_sub_exact_le
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A W B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ}
    {idx : ℕ → ι} {cα α cmax : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (hcmax : 0 ≤ cmax)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (i : ι), (hA_herm n).eigenvalues i ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (hB_entry : ∀ n (u v : ι), |B n u v| ≤ α) (hs_bound : ∀ n, |s n| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    {L h : ℕ} (hdiff : ∀ m < L, A m + W m = A (m + 1))
    {k : Fin (L + 1)} (hk : k.1 + h + 1 < L)
    (hW : ∀ m ∈ Finset.Ico k.1 L, W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m))
    (hBA : ∀ m ∈ Finset.Ico k.1 (L - 1), B m = A (m + 1) ∨ B (m + 1) = A (m + 1))
    (hreach : ∀ m ∈ Finset.Ico k.1 (L - 1), G.Reachable (idx m) (idx (m + 1)))
    (hkatz : ∀ i : ι, |katzCentrality (A L) i| ≤ cmax) :
    euclidNorm
        (blockVecEntry (multiplexKatzVec (prefixSupraMatrix A W (L + 1)) -
          algWithTruncation A W L h (multiplexKatzVec (prefixSupraMatrix A W L))) k) ≤
      blockDecayPrefactor cα α gmax k.1 L cmax * (decayRate cα) ^
        (∑ m ∈ Finset.Ico k.1 (L - 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
  have hunit : ∀ m ≤ L, IsUnit (1 - A m) := fun m _ ↦
    resolvent_isUnit_of_eigenvalues_Icc (hA_herm m) hc1 (hA_spec m)
  rw [(algWithTruncation_eq_exact_of_exact_input L h hunit hdiff).2.2 k hk, prefixSupraMatrix_def]
  have hkl : k < Fin.last L := by change k.1 < L; omega
  simpa only [Fin.val_last] using
    blockEntry_resolvent_failureAwareSupraMatrix_mulVec_one_euclidNorm_le
      hc0 hc1 hα hcmax hA_herm hA_spec hA_supp hB_diag hB_supp hB_entry hs_bound hdeg hkl
      hW hBA hreach hkatz

/-- Iterated truncated centrality trajectory starting from `c_0 = K(A_0) 1` on `1` layer and
applying `algWithTruncation` at each new layer `n + 1`. -/
noncomputable def recursiveTruncatedCentrality (A W : ℕ → Matrix ι ι ℝ) (h : ℕ) :
    (n : ℕ) → (Fin (n + 1) × ι) → ℝ
  | 0 => ofBlockVec fun _ : Fin 1 ↦ katzCentrality (A 0)
  | n + 1 => algWithTruncation A W (n + 1) h (recursiveTruncatedCentrality A W h n)

lemma recursiveTruncatedCentrality_zero (A W : ℕ → Matrix ι ι ℝ) (h : ℕ) :
    recursiveTruncatedCentrality A W h 0 =
      ofBlockVec fun _ : Fin 1 ↦ katzCentrality (A 0) := by rw [recursiveTruncatedCentrality]

lemma recursiveTruncatedCentrality_succ (A W : ℕ → Matrix ι ι ℝ) (h n : ℕ) :
    recursiveTruncatedCentrality A W h (n + 1) =
      algWithTruncation A W (n + 1) h (recursiveTruncatedCentrality A W h n) := by
  rw [recursiveTruncatedCentrality]

/-- At step `0`, the recursive truncated trajectory matches the single-layer exact multiplex
Katz centrality vector. -/
theorem recursiveTruncatedCentrality_zero_eq_exact {A W : ℕ → Matrix ι ι ℝ} (h : ℕ)
    (hunit0 : IsUnit (1 - A 0)) :
    recursiveTruncatedCentrality A W h 0 = multiplexKatzVec (prefixSupraMatrix A W 1) := by
  refine ext_blockVec fun k ↦ ?_
  have hk : k = 0 := Fin.ext (Fin.val_eq_zero k)
  subst hk
  rw [recursiveTruncatedCentrality_zero, blockVecEntry_ofBlockVec, multiplexKatzVec_def,
    blockVecEntry_mulVec, Finset.sum_eq_single (0 : Fin 1)]
  · rw [blockEntry_resolvent_prefixSupraMatrix_of_le
        (fun m hm ↦ by have hm0 : m = 0 := (by omega); subst hm0; exact hunit0) le_rfl,
      blockChainProd_self, one_mul, blockVecEntry_one, katzCentrality_def]
    rfl
  · intro m _ hm
    exact absurd (Fin.ext (Fin.val_eq_zero m)) hm
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Zero truncation error at step `0`. -/
theorem recursiveTruncatedCentrality_zero_sub_exact {A W : ℕ → Matrix ι ι ℝ} (h : ℕ)
    (hunit0 : IsUnit (1 - A 0)) :
    recursiveTruncatedCentrality A W h 0 - multiplexKatzVec (prefixSupraMatrix A W 1) = 0 :=
  sub_eq_zero.mpr (recursiveTruncatedCentrality_zero_eq_exact h hunit0)

/-- At every step `n`, the newest block `Fin.last n` of `recursiveTruncatedCentrality` is
exact and equal to `K(A_n) 1`. -/
theorem lastBlockVec_recursiveTruncatedCentrality (A W : ℕ → Matrix ι ι ℝ) (h n : ℕ) :
    lastBlockVec (recursiveTruncatedCentrality A W h n) = katzCentrality (A n) := by
  cases n with
  | zero => simp [lastBlockVec_def, recursiveTruncatedCentrality_zero]
  | succ n =>
      rw [recursiveTruncatedCentrality_succ, algWithTruncation_def, lastBlockVec_def,
        blockVecEntry_add, blockVecEntry_appendBlockVec_last, zero_add,
        blockVecEntry_ofBlockVec, Fin.val_last,
        ite_eq_left_iff.mpr (fun hle ↦ absurd (by omega) hle), Nat.sub_self]; rfl

/-- Step-wise error independence: at step `n + 1`, the update added by `algWithTruncation` is
unaffected by prior truncation errors and equals `truncatedUpdateVec A W (n + 1) h`. -/
theorem recursiveTruncatedCentrality_succ_eq {A W : ℕ → Matrix ι ι ℝ} (h n : ℕ)
    (hunit : ∀ m ≤ n + 1, IsUnit (1 - A m)) (hdiff : ∀ m < n + 1, A m + W m = A (m + 1)) :
    recursiveTruncatedCentrality A W h (n + 1) =
      appendBlockVec (recursiveTruncatedCentrality A W h n) 0 +
        truncatedUpdateVec A W (n + 1) h := by
  have hstep := (algWithTruncation_eq_exact_of_exact_input (n + 1) h hunit hdiff).1
  rw [algWithTruncation_def] at hstep
  have htail := add_left_cancel hstep
  have hback : ∀ d : ℕ,
      truncBackwardBlock A W (n + 1) (recursiveTruncatedCentrality A W h n) d =
        truncBackwardBlock A W (n + 1)
          (multiplexKatzVec (prefixSupraMatrix A W (n + 1))) d := by
    intro d; induction d with
    | zero => rfl
    | succ d ih =>
        cases d with
        | zero =>
            simp only [truncBackwardBlock, Nat.add_sub_cancel]
            have h1 : blockVecEntry (recursiveTruncatedCentrality A W h n)
                ⟨n, by omega⟩ = katzCentrality (A n) := by
              rw [show (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n from Fin.ext rfl,
                ← lastBlockVec_def]
              exact lastBlockVec_recursiveTruncatedCentrality A W h n
            have h2 : blockVecEntry (multiplexKatzVec (prefixSupraMatrix A W (n + 1)))
                ⟨n, by omega⟩ = katzCentrality (A n) := by
              rw [show (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n from Fin.ext rfl,
                ← lastBlockVec_def]
              exact multiplexKatzVec_succ_last_eq n (fun m hm ↦ hunit m (by omega))
            simp only [h1, h2]
        | succ d => simp only [truncBackwardBlock, ih]
  rw [recursiveTruncatedCentrality_succ, algWithTruncation_def]; congr 1; rw [← htail]
  refine ext_blockVec fun k ↦ ?_; simp only [blockVecEntry_ofBlockVec]
  split_ifs <;> simp [hback]

/-- Additive cumulated error recurrence across consecutive truncated updates. -/
theorem recursiveTruncatedCentrality_sub_exact_succ {A W : ℕ → Matrix ι ι ℝ} (h n : ℕ)
    (hunit : ∀ m ≤ n + 1, IsUnit (1 - A m)) (hdiff : ∀ m < n + 1, A m + W m = A (m + 1)) :
    recursiveTruncatedCentrality A W h (n + 1) -
        multiplexKatzVec (prefixSupraMatrix A W (n + 2)) =
      appendBlockVec
        (recursiveTruncatedCentrality A W h n -
          multiplexKatzVec (prefixSupraMatrix A W (n + 1))) 0 +
        (truncatedUpdateVec A W (n + 1) h - exactUpdateVec A W (n + 1)) := by
  rw [recursiveTruncatedCentrality_succ_eq h n hunit hdiff,
    multiplexKatzVec_succ_eq_append_add_exactUpdateVec (n + 1) hunit,
    add_sub_add_comm, ← appendBlockVec_sub, sub_zero]

omit [DecidableEq ι] in
private lemma euclidNorm_appendBlockVec_zero {L : ℕ} (u : (Fin L × ι) → ℝ) :
    euclidNorm (appendBlockVec u 0) = euclidNorm u := by
  rw [euclidNorm_def, euclidNorm_def]
  congr 1
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  have htail : ∑ i : ι, appendBlockVec u 0 (Fin.last L, i) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [appendBlockVec_def]
  rw [htail, add_zero, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [appendBlockVec_def]

/-- Step-wise `ℓ₂` norm bound for the cumulated truncation error: errors across repeated updates
are cumulated additively without amplification. -/
theorem euclidNorm_recursiveTruncatedCentrality_sub_exact_succ_le
    {A W : ℕ → Matrix ι ι ℝ} (h n : ℕ)
    (hunit : ∀ m ≤ n + 1, IsUnit (1 - A m)) (hdiff : ∀ m < n + 1, A m + W m = A (m + 1)) :
    euclidNorm (recursiveTruncatedCentrality A W h (n + 1) -
        multiplexKatzVec (prefixSupraMatrix A W (n + 2))) ≤
      euclidNorm (recursiveTruncatedCentrality A W h n -
        multiplexKatzVec (prefixSupraMatrix A W (n + 1))) +
      euclidNorm (truncatedUpdateVec A W (n + 1) h - exactUpdateVec A W (n + 1)) := by
  rw [recursiveTruncatedCentrality_sub_exact_succ h n hunit hdiff]
  refine le_trans (euclidNorm_add_le _ _) ?_
  rw [euclidNorm_appendBlockVec_zero]

/-- Cumulative `ℓ₂` truncation error after `K` incremental updates is bounded by the sum of the
single-step truncation errors. -/
theorem euclidNorm_recursiveTruncatedCentrality_sub_exact_le
    {A W : ℕ → Matrix ι ι ℝ} (h K : ℕ)
    (hunit : ∀ m ≤ K, IsUnit (1 - A m)) (hdiff : ∀ m < K, A m + W m = A (m + 1)) :
    euclidNorm (recursiveTruncatedCentrality A W h K -
        multiplexKatzVec (prefixSupraMatrix A W (K + 1))) ≤
      ∑ j ∈ Finset.range K,
        euclidNorm (truncatedUpdateVec A W (j + 1) h - exactUpdateVec A W (j + 1)) := by
  induction K with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty,
      recursiveTruncatedCentrality_zero_sub_exact h (hunit 0 le_rfl), euclidNorm_zero]
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have ih' := ih (fun m hm ↦ hunit m (by omega)) (fun m hm ↦ hdiff m (by omega))
    have hstep := euclidNorm_recursiveTruncatedCentrality_sub_exact_succ_le h K hunit hdiff
    linarith

omit [DecidableEq ι] in
/-- Matrix Frobenius norm `‖M‖_F = √(∑ i, ∑ j, M i j ^ 2)`. -/
noncomputable def frobeniusNorm {κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, ∑ j : κ, M i j ^ 2)

omit [DecidableEq ι] in
lemma frobeniusNorm_def {κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) :
    frobeniusNorm M = Real.sqrt (∑ i : ι, ∑ j : κ, M i j ^ 2) := by
  rfl

omit [DecidableEq ι] in
/-- Frobenius norm of the `ι × Fin L` matricization of a block vector `v : (Fin L × ι) → ℝ`
equals its Euclidean norm `euclidNorm v`. -/
theorem frobeniusNorm_matricize_eq_euclidNorm {L : ℕ} (v : (Fin L × ι) → ℝ) :
    frobeniusNorm (Matrix.of fun i (ℓ : Fin L) ↦ blockVecEntry v ℓ i) = euclidNorm v := by
  rw [frobeniusNorm_def, euclidNorm_def]
  congr 1
  simp only [Matrix.of_apply, blockVecEntry_apply]
  rw [Finset.sum_comm, Fintype.sum_prod_type]

/-- Frobenius-norm cumulated error bound on the matricized `ι × Fin (K + 1)` centrality matrices
`C̄_{K+1} - C_{K+1}` after `K` recursive truncated updates. -/
theorem frobeniusNorm_recursiveTruncatedCentrality_sub_exact_le
    {A W : ℕ → Matrix ι ι ℝ} (h K : ℕ)
    (hunit : ∀ m ≤ K, IsUnit (1 - A m)) (hdiff : ∀ m < K, A m + W m = A (m + 1)) :
    frobeniusNorm
        ((Matrix.of fun i ℓ ↦ blockVecEntry (recursiveTruncatedCentrality A W h K) ℓ i) -
          multiplexKatzMatrix (prefixSupraMatrix A W (K + 1))) ≤
      ∑ j ∈ Finset.range K,
        euclidNorm (truncatedUpdateVec A W (j + 1) h - exactUpdateVec A W (j + 1)) := by
  have hmat :
      (Matrix.of fun i ℓ ↦ blockVecEntry (recursiveTruncatedCentrality A W h K) ℓ i) -
          multiplexKatzMatrix (prefixSupraMatrix A W (K + 1)) =
        Matrix.of fun i ℓ ↦
          blockVecEntry
            (recursiveTruncatedCentrality A W h K -
              multiplexKatzVec (prefixSupraMatrix A W (K + 1))) ℓ i := by
    ext i ℓ
    simp [Matrix.sub_apply]
  rw [hmat, frobeniusNorm_matricize_eq_euclidNorm]
  exact euclidNorm_recursiveTruncatedCentrality_sub_exact_le h K hunit hdiff

end IncrementalUpdates

section MarginalCentralityUpdates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mul_kme_eq_sum {A W : ℕ → Matrix ι ι ℝ} (L : ℕ) (i : ι) :
    (L : ℝ) * kme (prefixSupraMatrix A W L) i =
      ∑ ℓ : Fin L, blockVecEntry (multiplexKatzVec (prefixSupraMatrix A W L)) ℓ i := by
  rw [kme_def]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
    field_simp [hLne]; simp

/-- Exact incremental update of the marginal edge Katz centrality `KME(i)` from `L` to `L + 1`
layers. -/
theorem kme_succ_eq {A W : ℕ → Matrix ι ι ℝ} (L : ℕ)
    (hunit : ∀ m ≤ L, IsUnit (1 - A m)) (i : ι) :
    kme (prefixSupraMatrix A W (L + 1)) i =
      (1 / ((L + 1 : ℕ) : ℝ)) *
        ((L : ℝ) * kme (prefixSupraMatrix A W L) i +
          ∑ ℓ : Fin (L + 1),
            (blockEntry (resolvent (prefixSupraMatrix A W (L + 1))) ℓ (Fin.last L) *ᵥ 1) i) := by
  rw [kme_def, mul_kme_eq_sum]; congr 1
  simp only [multiplexKatzMatrix_apply, multiplexKatzVec_succ_eq_append_add_exactUpdateVec L hunit,
    blockVecEntry_add, Pi.add_apply, blockVecEntry_exactUpdateVec, Fin.sum_univ_castSucc,
    blockVecEntry_appendBlockVec_castSucc, blockVecEntry_appendBlockVec_last, Pi.zero_apply,
    Finset.sum_add_distrib]; abel

/-- Truncated marginal edge Katz centrality after adding layer `L + 1` via `algWithTruncation`. -/
noncomputable def truncatedKme (A W : ℕ → Matrix ι ι ℝ) (L h : ℕ)
    (cL : (Fin L × ι) → ℝ) (i : ι) : ℝ :=
  (1 / ((L + 1 : ℕ) : ℝ)) *
    ∑ ℓ : Fin (L + 1), blockVecEntry (algWithTruncation A W L h cL) ℓ i

lemma truncatedKme_def (A W : ℕ → Matrix ι ι ℝ) (L h : ℕ) (cL : (Fin L × ι) → ℝ) (i : ι) :
    truncatedKme A W L h cL i =
      (1 / ((L + 1 : ℕ) : ℝ)) *
        ∑ ℓ : Fin (L + 1), blockVecEntry (algWithTruncation A W L h cL) ℓ i := by
  unfold truncatedKme; rfl

/-- Truncated incremental update of `KME(i)` from `L` to `L + 1` layers. -/
theorem truncatedKme_succ_eq {A W : ℕ → Matrix ι ι ℝ} (L h : ℕ)
    (hunit : ∀ m ≤ L, IsUnit (1 - A m)) (hdiff : ∀ m < L, A m + W m = A (m + 1)) (i : ι) :
    truncatedKme A W L h (multiplexKatzVec (prefixSupraMatrix A W L)) i =
      (1 / ((L + 1 : ℕ) : ℝ)) *
        ((L : ℝ) * kme (prefixSupraMatrix A W L) i +
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (L + 1) ↦ L ≤ ℓ.1 + h + 1),
            (blockEntry (resolvent (prefixSupraMatrix A W (L + 1))) ℓ (Fin.last L) *ᵥ 1) i) := by
  rw [truncatedKme_def, mul_kme_eq_sum,
    (algWithTruncation_eq_exact_of_exact_input L h hunit hdiff).1]; congr 1
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  simp only [blockVecEntry_add, Pi.add_apply, blockVecEntry_appendBlockVec_castSucc,
    blockVecEntry_appendBlockVec_last, Pi.zero_apply, zero_add,
    blockVecEntry_truncatedUpdateVec, blockVecEntry_exactUpdateVec, Finset.sum_add_distrib]
  have hsplit : ∀ x : Fin (L + 1),
      (if L ≤ x.1 + h + 1 then
        blockEntry (resolvent (prefixSupraMatrix A W (L + 1))) x (Fin.last L) *ᵥ 1
      else 0) i =
      if L ≤ x.1 + h + 1 then
        (blockEntry (resolvent (prefixSupraMatrix A W (L + 1))) x (Fin.last L) *ᵥ 1) i
      else 0 := fun x ↦ by split_ifs <;> rfl
  simp_rw [hsplit]; rw [Fin.sum_univ_castSucc]; abel

/-- Exact incremental update of the marginal layer Katz centrality `KML(k)` for an existing layer
`k : Fin L`. -/
theorem kml_succ_of_lt {A W : ℕ → Matrix ι ι ℝ} {L : ℕ}
    (hunit : ∀ m ≤ L, IsUnit (1 - A m)) (k : Fin L) :
    kml (prefixSupraMatrix A W (L + 1)) k.castSucc =
      kml (prefixSupraMatrix A W L) k +
        ∑ i : ι, (blockEntry (resolvent (prefixSupraMatrix A W (L + 1)))
          k.castSucc (Fin.last L) *ᵥ 1) i := by
  simp only [kml_def, multiplexKatzMatrix_apply,
    multiplexKatzVec_succ_eq_append_add_exactUpdateVec L hunit,
    blockVecEntry_add, Pi.add_apply, blockVecEntry_appendBlockVec_castSucc,
    blockVecEntry_exactUpdateVec, Finset.sum_add_distrib]

/-- Exact marginal layer Katz centrality of the newly added layer `Fin.last L`. -/
theorem kml_succ_last {A W : ℕ → Matrix ι ι ℝ} (L : ℕ) (hunit : ∀ m ≤ L, IsUnit (1 - A m)) :
    kml (prefixSupraMatrix A W (L + 1)) (Fin.last L) = ∑ i : ι, katzCentrality (A L) i := by
  simp only [kml_def, multiplexKatzMatrix_apply, ← lastBlockVec_def,
    multiplexKatzVec_succ_last_eq L hunit]

/-- Truncated marginal layer Katz centrality after adding layer `L + 1` via `algWithTruncation`. -/
noncomputable def truncatedKml (A W : ℕ → Matrix ι ι ℝ) (L h : ℕ)
    (cL : (Fin L × ι) → ℝ) (ℓ : Fin (L + 1)) : ℝ :=
  ∑ i : ι, blockVecEntry (algWithTruncation A W L h cL) ℓ i

lemma truncatedKml_def (A W : ℕ → Matrix ι ι ℝ) (L h : ℕ)
    (cL : (Fin L × ι) → ℝ) (ℓ : Fin (L + 1)) :
    truncatedKml A W L h cL ℓ = ∑ i : ι, blockVecEntry (algWithTruncation A W L h cL) ℓ i := by
  unfold truncatedKml; rfl

/-- Truncated marginal layer centrality agrees with `kml` on retained blocks `L ≤ ℓ.1 + h + 1`
and preserves the previous `L`-layer marginal centrality on discarded blocks. -/
theorem truncatedKml_succ_eq {A W : ℕ → Matrix ι ι ℝ} (L h : ℕ)
    (hunit : ∀ m ≤ L, IsUnit (1 - A m))
    (hdiff : ∀ m < L, A m + W m = A (m + 1)) (ℓ : Fin (L + 1)) :
    truncatedKml A W L h (multiplexKatzVec (prefixSupraMatrix A W L)) ℓ =
      if hℓ : L ≤ ℓ.1 + h + 1 then
        kml (prefixSupraMatrix A W (L + 1)) ℓ
      else
        kml (prefixSupraMatrix A W L) ⟨ℓ.1, by have := ℓ.isLt; omega⟩ := by
  have ⟨hmain, hret, _⟩ := algWithTruncation_eq_exact_of_exact_input L h hunit hdiff
  rw [truncatedKml_def]
  split_ifs with hℓ
  · simp only [kml_def, multiplexKatzMatrix_apply, hret ℓ hℓ]
  · have hlt : ℓ.1 < L := by have := ℓ.isLt; omega
    have hℓ_eq : ℓ = (⟨ℓ.1, hlt⟩ : Fin L).castSucc := Fin.ext rfl
    rw [hmain]; conv_lhs => rw [hℓ_eq]
    simp only [kml_def, multiplexKatzMatrix_apply, blockVecEntry_add, Pi.add_apply,
      blockVecEntry_appendBlockVec_castSucc, blockVecEntry_truncatedUpdateVec, Fin.val_castSucc,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hℓ), Pi.zero_apply, add_zero]

end MarginalCentralityUpdates

section ParallelScalingMetrics

/-- Strong-scaling parallel efficiency `E(p) = T(1) / (p * T(p))` on `p` workers. -/
noncomputable def strongScalingEfficiency (T : ℕ → ℝ) (p : ℕ) : ℝ := T 1 / ((p : ℝ) * T p)

lemma strongScalingEfficiency_def (T : ℕ → ℝ) (p : ℕ) :
    strongScalingEfficiency T p = T 1 / ((p : ℝ) * T p) := by unfold strongScalingEfficiency; rfl

/-- Unit-worker strong-scaling efficiency equals `1` when `T 1 ≠ 0`. -/
theorem strongScalingEfficiency_one {T : ℕ → ℝ} (hT : T 1 ≠ 0) :
    strongScalingEfficiency T 1 = 1 := by rw [strongScalingEfficiency_def]; simp [hT]

/-- Weak-scaling parallel efficiency `E(p) = T(1) / T(p)` on `p` workers. -/
noncomputable def weakScalingEfficiency (T : ℕ → ℝ) (p : ℕ) : ℝ := T 1 / T p

lemma weakScalingEfficiency_def (T : ℕ → ℝ) (p : ℕ) :
    weakScalingEfficiency T p = T 1 / T p := by unfold weakScalingEfficiency; rfl

/-- Unit-worker weak-scaling efficiency equals `1` when `T 1 ≠ 0`. -/
theorem weakScalingEfficiency_one {T : ℕ → ℝ} (hT : T 1 ≠ 0) :
    weakScalingEfficiency T 1 = 1 := by rw [weakScalingEfficiency_def]; exact div_self hT

/-- Parallel slowdown factor `T(p) / T(1)` when `p` workers repeat a fixed task. -/
noncomputable def slowdownFactor (T : ℕ → ℝ) (p : ℕ) : ℝ := T p / T 1

lemma slowdownFactor_def (T : ℕ → ℝ) (p : ℕ) :
    slowdownFactor T p = T p / T 1 := by unfold slowdownFactor; rfl

/-- Unit-worker slowdown factor equals `1` when `T 1 ≠ 0`. -/
theorem slowdownFactor_one {T : ℕ → ℝ} (hT : T 1 ≠ 0) :
    slowdownFactor T 1 = 1 := by rw [slowdownFactor_def]; exact div_self hT

end ParallelScalingMetrics

end Papers.arxiv_2609_24638

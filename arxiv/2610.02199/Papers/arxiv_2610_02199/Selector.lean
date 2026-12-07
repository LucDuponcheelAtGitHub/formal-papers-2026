module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jichao Jiang, Cristian McGee, El Houcine
   Bergou, HanQin Cai, Aritra Dutta, "TACO: Ternary Absolute-max Column-wise One-sparse
   Optimizer for LLM Fine-Tuning", arXiv:2610.02199 (v2), https://arxiv.org/abs/2610.02199.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02199.Geometry
public import Mathlib.Basic.Real.Sign

/-!
# TACO Selector, Heavy Hitters, and Multilayer Steepest Descent

This module formalizes the columnwise absolute-max selector $\mathcal{S}$, the top-$k$ heavy-hitter
operator $\mathcal{H}_k$, local steepest-descent optimality in single-matrix and multilayer
settings, and the multilayer sign discrepancy counterexample (`Erratum 1`) of `arXiv:2610.02199v2`.

## Main declarations

* `IsArgmaxAbs`, `rowIndexPick`, `tacoSelectorWith`, `tacoSelector`, `tacoDirectionWith`,
  `tacoDirection`: columnwise absolute-max selector $\mathcal{S}$ with deterministic tie-breaking,
  ternary and one-sparse bounds, and exact local optimality (`taco_local_minimizer`).
* `heavyHitterRank`, `heavyHitter`: columnwise top-$k$ hard-thresholding operator $\mathcal{H}_k$,
  cardinality bounds (`heavyHitter_support_card_le`), nonzero scaling invariance, and
  preservation of $\mathcal{S}$ (`tacoSelector_heavyHitter`).
* `multilayerNorm`, `multilayerFrobInner`, `multilayerDualNorm`, `multilayer_local_minimizer`:
  product-space operator norm, sum dual norm, and corrected simultaneous layerwise minimizer.
* `erratum_multilayer_sign_counterexample`, `erratum_multilayer_two_layer_counterexample`:
  counterexamples witnessing the omitted minus sign in the multilayer minimizer formula in
  `Appendix.tex`.

## Source correspondence

* `taco.tex` lines 311–340, lines 545–550 ($\mathcal{H}_k$).
* `Appendix.tex` lines 72–99 (multilayer analysis), line 188 (row-index tie-breaking).

## Formalization Notes

In `Appendix.tex` (line 93 of `arXiv:2610.02199v2`), the minimizer of
$\min_D \sum_\ell \langle G^{(\ell)}, D^{(\ell)} \rangle_F$ subject to $\mathcal{N}(D) \le 1$ is
written as $D^{(\ell)} = \frac{m_\ell}{n_\ell} \mathcal{S}(G^{(\ell)})$ without the minus sign,
which maximizes rather than minimizes the linear objective (witnessed both on `1 × 1` matrices in
`erratum_multilayer_sign_counterexample` and on a two-layer `2 × 3` and `3 × 2` tuple in
`erratum_multilayer_two_layer_counterexample`). The repaired statement in
`multilayer_local_minimizer` uses $D^\star = -\frac{m_\ell}{n_\ell}\mathcal{S}(G^{(\ell)})$.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2610_02199

private lemma mul_sign_self (x : ℝ) : x * Real.sign x = |x| := by
  obtain hn | rfl | hp := lt_trichotomy x 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn, mul_neg_one]
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, mul_one]

/-! ### 1. TACO Selection Operator, Tie-Breaking, and Local Minimizer -/

section SelectorAndLocalProblem

/-- Predicate stating that `pick : (m → ℝ) → m` always selects a coordinate maximizing `|v i|`. -/
def IsArgmaxAbs {m : Type*} (pick : (m → ℝ) → m) : Prop :=
  ∀ (v : m → ℝ) (i : m), |v i| ≤ |v (pick v)|

@[simp, grind =]
theorem isArgmaxAbs_iff {m : Type*} (pick : (m → ℝ) → m) :
    IsArgmaxAbs pick ↔ ∀ (v : m → ℝ) (i : m), |v i| ≤ |v (pick v)| :=
  Iff.rfl

/-- Canonical tie-breaking selector picking the smallest row index achieving the maximum
entry magnitude in a column `v : m → ℝ`. -/
noncomputable def rowIndexPick {m : Type*} [Fintype m] [Nonempty m] [LinearOrder m]
    (v : m → ℝ) : m :=
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ |v i|
  let S : Finset m := Finset.univ.filter fun i : m ↦ |v i| = M
  S.min' (by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : m ↦ |v i|)
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.symm⟩⟩)

/-- `rowIndexPick` achieves the maximum magnitude and breaks ties by minimal row index. -/
theorem rowIndexPick_spec {m : Type*} [Fintype m] [Nonempty m] [LinearOrder m]
    (v : m → ℝ) :
    (∀ i : m, |v i| ≤ |v (rowIndexPick v)|) ∧
      (∀ i : m, |v i| = |v (rowIndexPick v)| → rowIndexPick v ≤ i) := by
  classical
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ |v i|
  let S : Finset m := Finset.univ.filter fun i : m ↦ |v i| = M
  have hS : S.Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : m ↦ |v i|)
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.symm⟩⟩
  have hmem : rowIndexPick v ∈ S := Finset.min'_mem S hS
  have hmax : |v (rowIndexPick v)| = M := (Finset.mem_filter.mp hmem).2
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hmax]
    exact Finset.le_sup' (fun r : m ↦ |v r|) (Finset.mem_univ i)
  · exact Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.trans hmax⟩)

theorem isArgmaxAbs_rowIndexPick {m : Type*} [Fintype m] [Nonempty m] [LinearOrder m] :
    IsArgmaxAbs (rowIndexPick (m := m)) :=
  fun v i ↦ (rowIndexPick_spec v).1 i

/-- `rowIndexPick` is invariant under scaling by any nonzero scalar `c ≠ 0`. -/
theorem rowIndexPick_smul_of_ne_zero {m : Type*} [Fintype m] [Nonempty m] [LinearOrder m]
    {c : ℝ} (hc : c ≠ 0) (v : m → ℝ) :
    rowIndexPick (fun i ↦ c * v i) = rowIndexPick v := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  obtain ⟨hmax_c, hmin_c⟩ := rowIndexPick_spec (fun i ↦ c * v i)
  obtain ⟨hmax_v, hmin_v⟩ := rowIndexPick_spec v
  apply le_antisymm
  · refine hmin_c (rowIndexPick v) ?_
    have h1 : |c * v (rowIndexPick v)| ≤ |c * v (rowIndexPick (fun i ↦ c * v i))| :=
      hmax_c (rowIndexPick v)
    have h2 : |v (rowIndexPick (fun i ↦ c * v i))| ≤ |v (rowIndexPick v)| :=
      hmax_v (rowIndexPick (fun i ↦ c * v i))
    have h2' : |c * v (rowIndexPick (fun i ↦ c * v i))| ≤ |c * v (rowIndexPick v)| := by
      simp only [abs_mul]; exact mul_le_mul_of_nonneg_left h2 hc_pos.le
    exact le_antisymm h1 h2'
  · refine hmin_v (rowIndexPick (fun i ↦ c * v i)) ?_
    have h1 : |c * v (rowIndexPick v)| ≤ |c * v (rowIndexPick (fun i ↦ c * v i))| :=
      hmax_c (rowIndexPick v)
    simp only [abs_mul] at h1
    have h1' : |v (rowIndexPick v)| ≤ |v (rowIndexPick (fun i ↦ c * v i))| :=
      le_of_mul_le_mul_left h1 hc_pos
    exact le_antisymm (hmax_v _) h1'

/-- Columnwise one-sparse ternary TACO selector `S(G)` parameterized by a deterministic column
argmax tie-breaking rule `pick`. -/
noncomputable def tacoSelectorWith {m n : Type*} (pick : (m → ℝ) → m)
    (G : Matrix m n ℝ) : Matrix m n ℝ := by
  classical
  exact fun i j ↦ if i = pick (fun r ↦ G r j) then Real.sign (G i j) else 0

/-- Definitional entry formula for `tacoSelectorWith`. -/
theorem tacoSelectorWith_def {m n : Type*} [DecidableEq m] (pick : (m → ℝ) → m)
    (G : Matrix m n ℝ) (i : m) (j : n) :
    tacoSelectorWith pick G i j =
      if i = pick (fun r ↦ G r j) then Real.sign (G i j) else 0 := by
  classical
  dsimp [tacoSelectorWith]
  split_ifs with h <;> simp [h]

/-- Canonical TACO selector `S(G)` with minimal-row-index tie-breaking. -/
noncomputable def tacoSelector {m n : Type*} [Fintype m] [Nonempty m] [LinearOrder m]
    (G : Matrix m n ℝ) : Matrix m n ℝ :=
  tacoSelectorWith rowIndexPick G

/-- Definitional relation between `tacoSelector` and `tacoSelectorWith rowIndexPick`. -/
theorem tacoSelector_def {m n : Type*} [Fintype m] [Nonempty m] [LinearOrder m]
    (G : Matrix m n ℝ) :
    tacoSelector G = tacoSelectorWith rowIndexPick G :=
  rfl

@[simp]
theorem tacoSelectorWith_zero {m n : Type*} (pick : (m → ℝ) → m) :
    tacoSelectorWith pick (0 : Matrix m n ℝ) = 0 := by
  classical
  ext i j
  rw [tacoSelectorWith_def]
  split_ifs <;> simp

@[simp]
theorem tacoSelector_zero {m n : Type*} [Fintype m] [Nonempty m] [LinearOrder m] :
    tacoSelector (0 : Matrix m n ℝ) = 0 :=
  tacoSelectorWith_zero rowIndexPick

/-- Every entry of `tacoSelectorWith pick G` is ternary, belonging to `{-1, 0, 1}`. -/
theorem tacoSelectorWith_ternary {m n : Type*} (pick : (m → ℝ) → m)
    (G : Matrix m n ℝ) (i : m) (j : n) :
    tacoSelectorWith pick G i j ∈ ({-1, 0, 1} : Set ℝ) := by
  classical
  rw [tacoSelectorWith_def]
  split_ifs
  · rcases Real.sign_apply_eq (G i j) with hs | hs | hs <;> simp [hs]
  · simp

/-- `tacoSelectorWith pick G` is columnwise one-sparse: at most one entry per column is nonzero. -/
theorem tacoSelectorWith_column_one_sparse {m n : Type*} [Fintype m] (pick : (m → ℝ) → m)
    (G : Matrix m n ℝ) (j : n) :
    (Finset.univ.filter fun i : m ↦ tacoSelectorWith pick G i j ≠ 0).card ≤ 1 := by
  classical
  let i₀ := pick (fun r ↦ G r j)
  refine (Finset.card_le_card (t := {i₀}) fun i hi ↦ ?_).trans (by simp)
  rw [Finset.mem_filter] at hi
  rw [Finset.mem_singleton]
  by_contra hne
  have hzero : tacoSelectorWith pick G i j = 0 := by
    rw [tacoSelectorWith_def]; split_ifs with h
    · exact absurd h hne
    · rfl
  exact hi.2 hzero

/-- Total support size of `tacoSelectorWith pick G` is at most `card n`. -/
theorem tacoSelectorWith_support_card_le {m n : Type*} [Fintype m] [Fintype n]
    (pick : (m → ℝ) → m) (G : Matrix m n ℝ) :
    (Finset.univ.filter fun p : m × n ↦ tacoSelectorWith pick G p.1 p.2 ≠ 0).card ≤
      Fintype.card n := by
  classical
  let S := Finset.univ.filter fun p : m × n ↦ tacoSelectorWith pick G p.1 p.2 ≠ 0
  have hsub : S ⊆ Finset.univ.image (fun j : n ↦ (pick (fun r ↦ G r j), j)) := by
    rintro ⟨i, j⟩ hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_image]
    refine ⟨j, Finset.mem_univ j, ?_⟩
    by_contra hne
    have hi : i ≠ pick (fun r ↦ G r j) := fun h ↦ hne (by simp [h])
    have hzero : tacoSelectorWith pick G i j = 0 := by
      rw [tacoSelectorWith_def]; split_ifs with h
      · exact absurd h hi
      · rfl
    exact hp.2 hzero
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_univ)

/-- TACO update direction `D(G) = (m / n) * S(G)` parameterized by `pick`. -/
noncomputable def tacoDirectionWith {m n : Type*} [Fintype m] [Fintype n]
    (pick : (m → ℝ) → m) (G : Matrix m n ℝ) : Matrix m n ℝ :=
  ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) • tacoSelectorWith pick G

/-- Canonical TACO update direction `D(G) = (m / n) * S(G)`. -/
noncomputable def tacoDirection {m n : Type*} [Fintype m] [Fintype n] [Nonempty m] [LinearOrder m]
    (G : Matrix m n ℝ) : Matrix m n ℝ :=
  tacoDirectionWith rowIndexPick G

theorem tacoDirectionWith_def {m n : Type*} [Fintype m] [Fintype n]
    (pick : (m → ℝ) → m) (G : Matrix m n ℝ) :
    tacoDirectionWith pick G =
      ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) • tacoSelectorWith pick G :=
  rfl

theorem tacoDirection_def {m n : Type*} [Fintype m] [Fintype n] [Nonempty m] [LinearOrder m]
    (G : Matrix m n ℝ) :
    tacoDirection G = tacoDirectionWith rowIndexPick G :=
  rfl

@[simp]
theorem tacoDirectionWith_zero {m n : Type*} [Fintype m] [Fintype n] (pick : (m → ℝ) → m) :
    tacoDirectionWith pick (0 : Matrix m n ℝ) = 0 := by
  simp [tacoDirectionWith_def]

@[simp]
theorem tacoDirection_zero {m n : Type*} [Fintype m] [Fintype n] [Nonempty m] [LinearOrder m] :
    tacoDirection (0 : Matrix m n ℝ) = 0 :=
  tacoDirectionWith_zero rowIndexPick

/-- `‖D(G)‖_{(1,n→1,m)} ≤ 1` for every `G` and every selector `pick`. -/
theorem tacoNorm_tacoDirectionWith_le {m n : Type*} [Fintype m] [Fintype n]
    (pick : (m → ℝ) → m) (G : Matrix m n ℝ) :
    tacoNorm (tacoDirectionWith pick G) ≤ 1 := by
  classical
  by_cases hm : IsEmpty m
  · simp [tacoNorm_eq]
  rw [not_isEmpty_iff] at hm
  by_cases hn : IsEmpty n
  · simp [tacoNorm_eq]
  rw [not_isEmpty_iff] at hn
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  rw [tacoNorm_eq_sup']
  have hc : 0 ≤ (Fintype.card m : ℝ) / (Fintype.card n : ℝ) := div_nonneg hm_pos.le hn_pos.le
  have hcol : ∀ j : n,
      ∑ i : m, |tacoDirectionWith pick G i j| ≤ (Fintype.card m : ℝ) / (Fintype.card n : ℝ) := by
    intro j
    calc
      ∑ i : m, |tacoDirectionWith pick G i j|
          = ∑ i : m, if i = pick (fun r ↦ G r j)
              then ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) * |Real.sign (G i j)| else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [tacoDirectionWith_def, Matrix.smul_apply, smul_eq_mul,
                tacoSelectorWith_def]
              split_ifs <;> simp [abs_mul, abs_of_nonneg hc]
      _ = ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) *
            |Real.sign (G (pick fun r ↦ G r j) j)| := by simp [Finset.sum_ite_eq']
      _ ≤ (Fintype.card m : ℝ) / (Fintype.card n : ℝ) := by
            refine mul_le_of_le_one_right hc ?_
            rcases Real.sign_apply_eq (G (pick fun r ↦ G r j) j) with hs | hs | hs <;>
              rw [hs] <;> norm_num
  calc
    ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
        Finset.univ.sup' Finset.univ_nonempty (fun j : n ↦ ∑ i : m, |tacoDirectionWith pick G i j|)
        ≤ ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
            ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) := by
            gcongr
            exact Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ hcol j
    _ = 1 := by field_simp [hm_pos.ne', hn_pos.ne']

/-- Exact pairing identity `⟨G, D(G)⟩_F = ‖G‖_{(1,n→1,m)^*}` for any valid `IsArgmaxAbs` pick. -/
theorem frobInner_tacoDirectionWith {m n : Type*} [Fintype m] [Fintype n]
    {pick : (m → ℝ) → m} (hpick : IsArgmaxAbs pick) (G : Matrix m n ℝ) :
    frobInner G (tacoDirectionWith pick G) = tacoDualNorm G := by
  classical
  by_cases hm : IsEmpty m
  · simp [frobInner_eq_sum, tacoDualNorm_eq]
  rw [not_isEmpty_iff] at hm
  by_cases hn : IsEmpty n
  · simp [frobInner_eq_sum, tacoDualNorm_eq]
  rw [not_isEmpty_iff] at hn
  rw [frobInner_eq_sum, Finset.sum_comm, tacoDualNorm_eq_sup', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let i₀ := pick (fun r ↦ G r j)
  have hmax_eq : Finset.univ.sup' Finset.univ_nonempty (fun r : m ↦ |G r j|) = |G i₀ j| :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun r _ ↦ hpick (fun k ↦ G k j) r)
      (Finset.le_sup' (fun r : m ↦ |G r j|) (Finset.mem_univ i₀))
  rw [hmax_eq]
  calc
    ∑ i : m, G i j * tacoDirectionWith pick G i j
        = ∑ i : m, if i = i₀
            then G i j * (((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) * Real.sign (G i j))
            else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [tacoDirectionWith_def, Matrix.smul_apply, smul_eq_mul, tacoSelectorWith_def]
            split_ifs with h
            · rfl
            · simp
    _ = G i₀ j * (((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) * Real.sign (G i₀ j)) := by
          simp [Finset.sum_ite_eq']
    _ = ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) * |G i₀ j| := by
          rw [mul_left_comm, mul_sign_self]

/-- Local steepest-descent optimality: `D★ = -(m / n) * S(G)` minimizes `⟨G, D⟩_F` over the unit
ball `{D | ‖D‖_{(1,n→1,m)} ≤ 1}` with minimum value `-‖G‖_{(1,n→1,m)^*}`. -/
theorem taco_local_minimizer {m n : Type*} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    {pick : (m → ℝ) → m} (hpick : IsArgmaxAbs pick) (G : Matrix m n ℝ) :
    tacoNorm (-tacoDirectionWith pick G) ≤ 1 ∧
      frobInner G (-tacoDirectionWith pick G) = -tacoDualNorm G ∧
      ∀ D : Matrix m n ℝ, tacoNorm D ≤ 1 →
        frobInner G (-tacoDirectionWith pick G) ≤ frobInner G D := by
  have hnorm : tacoNorm (-tacoDirectionWith pick G) ≤ 1 := by
    rw [← neg_one_smul ℝ, tacoNorm_smul, abs_neg, abs_one, one_mul]
    exact tacoNorm_tacoDirectionWith_le pick G
  have hval : frobInner G (-tacoDirectionWith pick G) = -tacoDualNorm G := by
    rw [frobInner_neg_right, frobInner_tacoDirectionWith hpick]
  refine ⟨hnorm, hval, fun D hD ↦ ?_⟩
  rw [hval]
  have habs := abs_frobInner_le_tacoDualNorm_mul_tacoNorm G D
  have hupper : |frobInner G D| ≤ tacoDualNorm G :=
    habs.trans (mul_le_of_le_one_right (tacoDualNorm_nonneg G) hD)
  linarith [(abs_le.mp hupper).1]

/-- Canonical row-index specialization of `taco_local_minimizer`: `-tacoDirection G` minimizes
`⟨G, D⟩_F` subject to `tacoNorm D ≤ 1` with minimum value `-tacoDualNorm G`. -/
theorem taco_local_minimizer_canonical {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] [LinearOrder m] (G : Matrix m n ℝ) :
    tacoNorm (-tacoDirection G) ≤ 1 ∧
      frobInner G (-tacoDirection G) = -tacoDualNorm G ∧
      ∀ D : Matrix m n ℝ, tacoNorm D ≤ 1 →
        frobInner G (-tacoDirection G) ≤ frobInner G D :=
  taco_local_minimizer isArgmaxAbs_rowIndexPick G

end SelectorAndLocalProblem

/-! ### 2. Heavy-Hitter Operator `H_k` -/

section HeavyHitter

/-- Strict descending-magnitude / ascending-row-index rank of row `i` within column `v : m → ℝ`:
counts rows strictly beating `i` in `(|v r|, -r)`. -/
noncomputable def heavyHitterRank {m : Type*} [Fintype m] [LinearOrder m]
    (v : m → ℝ) (i : m) : ℕ := by
  classical
  exact (Finset.univ.filter fun r : m ↦ |v i| < |v r| ∨ (|v r| = |v i| ∧ r < i)).card

/-- Columnwise top-`k` hard-thresholding operator `H_k` retaining the `k` largest-magnitude
entries in each column, breaking ties by minimal row index. -/
noncomputable def heavyHitter {m n : Type*} [Fintype m] [LinearOrder m]
    (k : ℕ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  fun i j ↦ if heavyHitterRank (fun r ↦ X r j) i < k then X i j else 0

theorem heavyHitter_def {m n : Type*} [Fintype m] [LinearOrder m]
    (k : ℕ) (X : Matrix m n ℝ) (i : m) (j : n) :
    heavyHitter k X i j =
      if heavyHitterRank (fun r ↦ X r j) i < k then X i j else 0 :=
  rfl

@[simp]
theorem heavyHitter_zero_k {m n : Type*} [Fintype m] [LinearOrder m] (X : Matrix m n ℝ) :
    heavyHitter 0 X = 0 := by
  ext i j; simp [heavyHitter_def]

@[simp]
theorem heavyHitter_zero_mat {m n : Type*} [Fintype m] [LinearOrder m] (k : ℕ) :
    heavyHitter k (0 : Matrix m n ℝ) = 0 := by
  ext i j
  rw [heavyHitter_def]
  split_ifs <;> rfl

/-- `heavyHitterRank` is invariant under multiplying a column by a nonzero scalar `c ≠ 0`. -/
theorem heavyHitterRank_smul_of_ne_zero {m : Type*} [Fintype m] [LinearOrder m]
    {c : ℝ} (hc : c ≠ 0) (v : m → ℝ) (i : m) :
    heavyHitterRank (fun r ↦ c * v r) i = heavyHitterRank v i := by
  classical
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  simp only [heavyHitterRank]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_mul]
  constructor
  · rintro (hlt | ⟨heq, hlt⟩)
    · left; exact lt_of_mul_lt_mul_left hlt hc_pos.le
    · right; exact ⟨mul_left_cancel₀ hc_pos.ne' heq, hlt⟩
  · rintro (hlt | ⟨heq, hlt⟩)
    · left; exact mul_lt_mul_of_pos_left hlt hc_pos
    · right; exact ⟨by rw [heq], hlt⟩

private lemma rank_lt_card_le {m : Type*} [Fintype m] [LinearOrder m]
    (v : m → ℝ) (k : ℕ) :
    (Finset.univ.filter fun i : m ↦ heavyHitterRank v i < k).card ≤ min k (Fintype.card m) := by
  classical
  have hcard : (Finset.univ.filter fun i : m ↦ heavyHitterRank v i < k).card ≤ k := by
    let S := Finset.univ.filter fun i : m ↦ heavyHitterRank v i < k
    have hinj : Function.Injective (fun i : m ↦ heavyHitterRank v i) := by
      intro i₁ i₂ heq
      have hcmp : ∀ a b : m, (|v b| < |v a| ∨ (|v a| = |v b| ∧ a < b)) →
          heavyHitterRank v a < heavyHitterRank v b := by
        intro a b hab
        have hsub : (Finset.univ.filter fun r : m ↦ |v a| < |v r| ∨ (|v r| = |v a| ∧ r < a)) ⊆
            Finset.univ.filter fun r : m ↦ |v b| < |v r| ∨ (|v r| = |v b| ∧ r < b) := by
          intro r hr
          rw [Finset.mem_filter] at hr ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hr.2 with hlt | ⟨heq', hlt'⟩
          · rcases hab with hab_lt | ⟨hab_eq, _⟩
            · left; exact hab_lt.trans hlt
            · left; simpa [hab_eq] using hlt
          · rcases hab with hab_lt | ⟨hab_eq, hab_r⟩
            · left; simpa [← heq'] using hab_lt
            · right; exact ⟨heq'.trans hab_eq, hlt'.trans hab_r⟩
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨a, ?_, ?_⟩)
        · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hab⟩
        · rw [Finset.mem_filter, not_and]
          intro _
          rintro (hlt | ⟨_, hlt⟩)
          · exact lt_irrefl _ hlt
          · exact lt_irrefl _ hlt
      rcases lt_trichotomy |v i₁| |v i₂| with hlt | heq' | hgt'
      · exact absurd heq (hcmp i₂ i₁ (Or.inl hlt)).ne'
      · rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
        · exact absurd heq (hcmp i₁ i₂ (Or.inr ⟨heq', hi⟩)).ne
        · rfl
        · exact absurd heq (hcmp i₂ i₁ (Or.inr ⟨heq'.symm, hi⟩)).ne'
      · exact absurd heq (hcmp i₁ i₂ (Or.inl hgt')).ne
    have hmap : (S.image (heavyHitterRank v)).card = S.card :=
      Finset.card_image_of_injective S hinj
    have hsub : S.image (heavyHitterRank v) ⊆ Finset.range k := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_range k)
    rw [hmap] at hle
    exact hle
  exact le_min hcard ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)

/-- Each column of `heavyHitter k X` has at most `min k (card m)` nonzero entries. -/
theorem heavyHitter_col_support_card_le {m n : Type*} [Fintype m] [LinearOrder m]
    (k : ℕ) (X : Matrix m n ℝ) (j : n) :
    (Finset.univ.filter fun i : m ↦ heavyHitter k X i j ≠ 0).card ≤ min k (Fintype.card m) := by
  classical
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (rank_lt_card_le (fun r ↦ X r j) k)
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ i, ?_⟩
  by_contra hge
  have hzero : heavyHitter k X i j = 0 :=
    by rw [heavyHitter_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hge
  exact hi.2 hzero

/-- Total nonzero count of `heavyHitter k X` is at most `min k (card m) * card n`. -/
theorem heavyHitter_support_card_le {m n : Type*} [Fintype m] [Fintype n] [LinearOrder m]
    (k : ℕ) (X : Matrix m n ℝ) :
    (Finset.univ.filter fun p : m × n ↦ heavyHitter k X p.1 p.2 ≠ 0).card ≤
      min k (Fintype.card m) * Fintype.card n := by
  classical
  let S := Finset.univ.filter fun p : m × n ↦ heavyHitter k X p.1 p.2 ≠ 0
  have hprod : ((Finset.univ : Finset n).sigma fun j ↦
      Finset.univ.filter fun i : m ↦ heavyHitter k X i j ≠ 0).card ≤
        min k (Fintype.card m) * Fintype.card n := by
    rw [Finset.card_sigma]
    calc
      ∑ j : n, (Finset.univ.filter fun i : m ↦ heavyHitter k X i j ≠ 0).card
          ≤ ∑ _ : n, min k (Fintype.card m) :=
            Finset.sum_le_sum fun j _ ↦ heavyHitter_col_support_card_le k X j
      _ = Fintype.card n * min k (Fintype.card m) := Finset.sum_const _
      _ = min k (Fintype.card m) * Fintype.card n := mul_comm _ _
  have himg : S.card ≤ (Finset.univ.sigma fun j : n ↦
      Finset.univ.filter fun i : m ↦ heavyHitter k X i j ≠ 0).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_
    · rintro ⟨i, j⟩ hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      exact Finset.mem_coe.mpr
        (Finset.mem_sigma.mpr ⟨Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp.2⟩⟩)
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      cases heq; rfl
  exact himg.trans hprod

/-- When `card m ≤ k`, `heavyHitter k X = X` (recovering dense history at `k = m`). -/
theorem heavyHitter_of_card_le {m n : Type*} [Fintype m] [LinearOrder m]
    {k : ℕ} (hk : Fintype.card m ≤ k) (X : Matrix m n ℝ) :
    heavyHitter k X = X := by
  classical
  ext i j
  have hlt : heavyHitterRank (fun r ↦ X r j) i < Fintype.card m := by
    refine Finset.card_lt_card
      (Finset.ssubset_iff_of_subset (Finset.filter_subset _ Finset.univ) |>.mpr
        ⟨i, Finset.mem_univ i, ?_⟩)
    rw [Finset.mem_filter, not_and]
    intro _
    rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h
  simp [heavyHitter_def, lt_of_lt_of_le hlt hk]

/-- For `k = 1`, if a row `r₀` strictly dominates all other rows of column `j` in magnitude, then
`heavyHitter 1 X · j` retains precisely row `r₀`. -/
theorem heavyHitter_one_eq_of_strict_top1 {m n : Type*} [Fintype m] [LinearOrder m]
    {X : Matrix m n ℝ} (j : n) {r₀ : m}
    (hdom : ∀ r : m, r ≠ r₀ → |X r j| < |X r₀ j|) (i : m) :
    heavyHitter 1 X i j = if i = r₀ then X i j else 0 := by
  rw [heavyHitter_def]
  by_cases hi : i = r₀
  · subst hi
    have h0 : heavyHitterRank (fun r ↦ X r j) i = 0 := by
      classical
      rw [heavyHitterRank, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hr
      by_cases hr0 : r = i
      · subst hr0
        rcases hr with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
      · have hlt := hdom r hr0
        rcases hr with h | ⟨heq, _⟩ <;> linarith
    simp [h0]
  · have hge : 1 ≤ heavyHitterRank (fun r ↦ X r j) i := by
      classical
      rw [heavyHitterRank]
      exact Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, Or.inl (hdom i hi)⟩⟩
    simp [hi, not_lt.mpr hge]

/-- For `k = 2`, if two distinct rows `r₁ ≠ r₂` strictly dominate all other rows of column `j`
in magnitude, then `heavyHitter 2 X · j` retains precisely rows `r₁` and `r₂`. -/
theorem heavyHitter_two_eq_of_strict_top2 {m n : Type*} [Fintype m] [LinearOrder m]
    {X : Matrix m n ℝ} (j : n) {r₁ r₂ : m} (hne : r₁ ≠ r₂)
    (hdom : ∀ r : m, r ≠ r₁ → r ≠ r₂ → |X r j| < |X r₁ j| ∧ |X r j| < |X r₂ j|) (i : m) :
    heavyHitter 2 X i j = if i = r₁ ∨ i = r₂ then X i j else 0 := by
  rw [heavyHitter_def]
  have hrank_r1 : heavyHitterRank (fun r ↦ X r j) r₁ < 2 := by
    classical
    unfold heavyHitterRank
    have hsub : (Finset.univ.filter fun r : m ↦
        |X r₁ j| < |X r j| ∨ (|X r j| = |X r₁ j| ∧ r < r₁)) ⊆ {r₂} := by
      intro r hr
      rw [Finset.mem_filter] at hr
      rw [Finset.mem_singleton]
      by_contra hr2
      by_cases hr1 : r = r₁
      · subst hr1
        rcases hr.2 with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
      · have hlt := (hdom r hr1 hr2).1
        rcases hr.2 with h | ⟨heq, _⟩ <;> linarith
    exact (Finset.card_le_card hsub).trans_lt (by simp)
  have hrank_r2 : heavyHitterRank (fun r ↦ X r j) r₂ < 2 := by
    classical
    unfold heavyHitterRank
    have hsub : (Finset.univ.filter fun r : m ↦
        |X r₂ j| < |X r j| ∨ (|X r j| = |X r₂ j| ∧ r < r₂)) ⊆ {r₁} := by
      intro r hr
      rw [Finset.mem_filter] at hr
      rw [Finset.mem_singleton]
      by_contra hr1
      by_cases hr2 : r = r₂
      · subst hr2
        rcases hr.2 with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
      · have hlt := (hdom r hr1 hr2).2
        rcases hr.2 with h | ⟨heq, _⟩ <;> linarith
    exact (Finset.card_le_card hsub).trans_lt (by simp)
  by_cases hi1 : i = r₁
  · subst hi1
    simp [hrank_r1]
  by_cases hi2 : i = r₂
  · subst hi2
    simp [hrank_r2]
  have hge : 2 ≤ heavyHitterRank (fun r ↦ X r j) i := by
    classical
    unfold heavyHitterRank
    have hdom_i := hdom i hi1 hi2
    have hsub : ({r₁, r₂} : Finset m) ⊆
        Finset.univ.filter fun r : m ↦ |X i j| < |X r j| ∨ (|X r j| = |X i j| ∧ r < i) := by
      intro r hr
      rw [Finset.mem_insert, Finset.mem_singleton] at hr
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ r, Or.inl ?_⟩
      rcases hr with rfl | rfl
      · exact hdom_i.1
      · exact hdom_i.2
    have hcard : ({r₁, r₂} : Finset m).card = 2 := Finset.card_pair hne
    simpa [hcard] using Finset.card_le_card hsub
  simp [hi1, hi2, not_lt.mpr hge]

/-- The row index winner `rowIndexPick v` has `heavyHitterRank v (rowIndexPick v) = 0`. -/
theorem heavyHitterRank_rowIndexPick {m : Type*} [Fintype m] [Nonempty m] [LinearOrder m]
    (v : m → ℝ) :
    heavyHitterRank v (rowIndexPick v) = 0 := by
  classical
  obtain ⟨hmax, hmin⟩ := rowIndexPick_spec v
  rw [heavyHitterRank, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _
  rintro (hlt | ⟨heq, hr⟩)
  · exact absurd (hmax r) (not_le_of_gt hlt)
  · exact absurd (hmin r heq) (not_le_of_gt hr)

/-- Retaining at least `1` heavy hitter per column (`1 ≤ k`) preserves the TACO selector:
`S(H_k(X)) = S(X)`. -/
theorem tacoSelector_heavyHitter {m n : Type*} [Fintype m] [Nonempty m] [LinearOrder m]
    {k : ℕ} (hk : 1 ≤ k) (X : Matrix m n ℝ) :
    tacoSelector (heavyHitter k X) = tacoSelector X := by
  classical
  have hpick : ∀ j : n,
      rowIndexPick (fun r ↦ heavyHitter k X r j) = rowIndexPick (fun r ↦ X r j) := by
    intro j
    let istar := rowIndexPick (fun r ↦ X r j)
    have hrank0 : heavyHitterRank (fun r ↦ X r j) istar < k := by
      have h0 := heavyHitterRank_rowIndexPick (fun r ↦ X r j)
      change heavyHitterRank (fun r ↦ X r j) istar = 0 at h0
      omega
    have hwin : heavyHitter k X istar j = X istar j := by
      rw [heavyHitter_def, ite_eq_left_iff.mpr (fun h ↦ absurd hrank0 h)]
    have hle : ∀ r : m, |heavyHitter k X r j| ≤ |X r j| := by
      intro r
      rw [heavyHitter_def]
      split_ifs <;> simp [abs_nonneg]
    obtain ⟨hmax_X, hmin_X⟩ := rowIndexPick_spec (fun r ↦ X r j)
    obtain ⟨hmax_H, hmin_H⟩ := rowIndexPick_spec (fun r ↦ heavyHitter k X r j)
    have heq_abs : |heavyHitter k X (rowIndexPick fun r ↦ heavyHitter k X r j) j| = |X istar j| :=
      le_antisymm ((hle _).trans (hmax_X _)) (by rw [← hwin]; exact hmax_H istar)
    have hsame_X : |X (rowIndexPick fun r ↦ heavyHitter k X r j) j| = |X istar j| :=
      le_antisymm (hmax_X _) (by rw [← heq_abs]; exact hle _)
    apply le_antisymm
    · refine hmin_H istar ?_; rw [hwin, heq_abs]
    · exact hmin_X _ hsame_X
  ext i j
  rw [tacoSelector_def, tacoSelectorWith_def, tacoSelector_def, tacoSelectorWith_def, hpick j]
  split_ifs with h
  · subst h
    have hrank0 : heavyHitterRank (fun r ↦ X r j) (rowIndexPick fun r ↦ X r j) < k := by
      rw [heavyHitterRank_rowIndexPick]; omega
    rw [heavyHitter_def, ite_eq_left_iff.mpr (fun h ↦ absurd hrank0 h)]
  · rfl

end HeavyHitter

/-! ### 3. Multilayer Analysis and Erratum 1 Counterexample -/

section Multilayer

/-- Product-space TACO norm `N(D) = max_ℓ ‖D^{(ℓ)}‖_{(1,n_ℓ→1,m_ℓ)}` across layers `l : ι`. -/
noncomputable def multilayerNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    {m n : ι → Type*} [∀ l, Fintype (m l)] [∀ l, Fintype (n l)]
    (D : ∀ l : ι, Matrix (m l) (n l) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦ tacoNorm (D l)

/-- Product-space Frobenius pairing `∑ ℓ ⟨G^{(ℓ)}, D^{(ℓ)}⟩_F`. -/
def multilayerFrobInner {ι : Type*} [Fintype ι]
    {m n : ι → Type*} [∀ l, Fintype (m l)] [∀ l, Fintype (n l)]
    (G D : ∀ l : ι, Matrix (m l) (n l) ℝ) : ℝ :=
  ∑ l : ι, frobInner (G l) (D l)

/-- Dual norm `N^*(G) = sup { ∑ ℓ ⟨G^{(ℓ)}, D^{(ℓ)}⟩_F | N(D) ≤ 1 }`. -/
noncomputable def multilayerDualNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    {m n : ι → Type*} [∀ l, Fintype (m l)] [∀ l, Fintype (n l)]
    (G : ∀ l : ι, Matrix (m l) (n l) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ D : ∀ l : ι, Matrix (m l) (n l) ℝ,
    multilayerNorm D ≤ 1 ∧ r = multilayerFrobInner G D}

/-- Closed form of the multilayer dual norm: `N^*(G) = ∑ ℓ ‖G^{(ℓ)}‖_{(1,n_ℓ→1,m_ℓ)^*}`. -/
theorem multilayerDualNorm_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {m n : ι → Type*} [∀ l, Fintype (m l)] [∀ l, Fintype (n l)]
    [∀ l, Nonempty (m l)] [∀ l, Nonempty (n l)]
    (G : ∀ l : ι, Matrix (m l) (n l) ℝ) :
    multilayerDualNorm G = ∑ l : ι, tacoDualNorm (G l) := by
  classical
  have hle : ∀ D : ∀ l : ι, Matrix (m l) (n l) ℝ, multilayerNorm D ≤ 1 →
      multilayerFrobInner G D ≤ ∑ l : ι, tacoDualNorm (G l) := by
    intro D hD
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hl : tacoNorm (D l) ≤ 1 :=
      (Finset.le_sup' (fun k : ι ↦ tacoNorm (D k)) (Finset.mem_univ l)).trans hD
    exact (frobInner_le_tacoDualNorm_mul_tacoNorm (G l) (D l)).trans
      (mul_le_of_le_one_right (tacoDualNorm_nonneg (G l)) hl)
  have hbdd : BddAbove {r : ℝ | ∃ D : ∀ l : ι, Matrix (m l) (n l) ℝ,
      multilayerNorm D ≤ 1 ∧ r = multilayerFrobInner G D} :=
    ⟨∑ l : ι, tacoDualNorm (G l), by rintro r ⟨D, hD, rfl⟩; exact hle D hD⟩
  apply le_antisymm
  · refine Real.sSup_le ?_ (Finset.sum_nonneg fun l _ ↦ tacoDualNorm_nonneg (G l))
    rintro r ⟨D, hD, rfl⟩; exact hle D hD
  · have hex : ∀ l : ι, ∀ v : m l → ℝ, ∃ i₀ : m l, ∀ i : m l, |v i| ≤ |v i₀| := by
      intro l v
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun r : m l ↦ |v r|)
      refine ⟨i₀, fun i ↦ ?_⟩
      rw [← hi₀]; exact Finset.le_sup' (fun r : m l ↦ |v r|) (Finset.mem_univ i)
    choose pickL hpickL using hex
    let Dstar : ∀ l : ι, Matrix (m l) (n l) ℝ := fun l ↦ tacoDirectionWith (pickL l) (G l)
    have hDstar_norm : multilayerNorm Dstar ≤ 1 :=
      Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ tacoNorm_tacoDirectionWith_le (pickL l) (G l)
    have hDstar_val : multilayerFrobInner G Dstar = ∑ l : ι, tacoDualNorm (G l) :=
      Finset.sum_congr rfl fun l _ ↦ frobInner_tacoDirectionWith (hpickL l) (G l)
    exact le_of_eq_of_le hDstar_val.symm (le_csSup hbdd ⟨Dstar, hDstar_norm, rfl⟩)

/-- Simultaneous layerwise steepest-descent minimizer: `D★^{(ℓ)} = -(m_ℓ / n_ℓ) * S(G^{(ℓ)})`
achieves the minimum `-N^*(G)` of `∑ ℓ ⟨G^{(ℓ)}, D^{(ℓ)}⟩_F` subject to `N(D) ≤ 1`. -/
theorem multilayer_local_minimizer {ι : Type*} [Fintype ι] [Nonempty ι]
    {m n : ι → Type*} [∀ l, Fintype (m l)] [∀ l, Fintype (n l)]
    [∀ l, Nonempty (m l)] [∀ l, Nonempty (n l)] [∀ l, LinearOrder (m l)]
    (G : ∀ l : ι, Matrix (m l) (n l) ℝ) :
    let Dstar : ∀ l : ι, Matrix (m l) (n l) ℝ := fun l ↦ -tacoDirection (G l)
    multilayerNorm Dstar ≤ 1 ∧
      multilayerFrobInner G Dstar = -multilayerDualNorm G ∧
      ∀ D : ∀ l : ι, Matrix (m l) (n l) ℝ, multilayerNorm D ≤ 1 →
        multilayerFrobInner G Dstar ≤ multilayerFrobInner G D := by
  intro Dstar
  have hnorm : multilayerNorm Dstar ≤ 1 :=
    Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
      (taco_local_minimizer isArgmaxAbs_rowIndexPick (G l)).1
  have hval : multilayerFrobInner G Dstar = -multilayerDualNorm G := by
    rw [multilayerDualNorm_eq]
    calc
      multilayerFrobInner G Dstar
          = ∑ l : ι, frobInner (G l) (-tacoDirection (G l)) := rfl
      _ = ∑ l : ι, -tacoDualNorm (G l) :=
            Finset.sum_congr rfl fun l _ ↦
              (taco_local_minimizer isArgmaxAbs_rowIndexPick (G l)).2.1
      _ = -(∑ l : ι, tacoDualNorm (G l)) :=
            Finset.sum_neg_distrib (f := fun l : ι ↦ tacoDualNorm (G l))
  refine ⟨hnorm, hval, fun D hD ↦ ?_⟩
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hl : tacoNorm (D l) ≤ 1 :=
    (Finset.le_sup' (fun k : ι ↦ tacoNorm (D k)) (Finset.mem_univ l)).trans hD
  exact (taco_local_minimizer isArgmaxAbs_rowIndexPick (G l)).2.2 (D l) hl

/-- Single-layer scalar witness showing that the unsigned direction `D_pos = tacoDirection G`
attains `+1` while `-D_pos` attains `-1 < 1` under `multilayerNorm ≤ 1`. -/
theorem erratum_multilayer_sign_counterexample :
    let G : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let Dpos : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun l ↦ tacoDirection (G l)
    let Dneg : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun l ↦ -tacoDirection (G l)
    multilayerNorm Dpos ≤ 1 ∧
      multilayerNorm Dneg ≤ 1 ∧
      multilayerFrobInner G Dneg = -1 ∧
      multilayerFrobInner G Dpos = 1 ∧
      multilayerFrobInner G Dneg < multilayerFrobInner G Dpos := by
  intro G Dpos Dneg
  have hS : ∀ l : Fin 1, tacoSelector (G l) = fun _ _ ↦ 1 := by
    intro l
    ext i j
    have hi : rowIndexPick (fun r : Fin 1 ↦ G l r j) = i := Subsingleton.elim _ _
    rw [tacoSelector_def, tacoSelectorWith_def]
    simp [hi, G]
  have hDpos_eq : ∀ l : Fin 1, Dpos l = fun _ _ ↦ 1 := by
    intro l
    ext i j
    dsimp only [Dpos]
    rw [tacoDirection_def, tacoDirectionWith_def, ← tacoSelector_def, hS l]
    simp only [Fintype.card_fin, Nat.cast_one, div_self one_ne_zero]
    change (1 : ℝ) * 1 = 1
    norm_num
  have hnorm_pos : multilayerNorm Dpos ≤ 1 :=
    Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
      tacoNorm_tacoDirectionWith_le rowIndexPick (G l)
  have hnorm_neg : multilayerNorm Dneg ≤ 1 := (multilayer_local_minimizer G).1
  have hval_pos : multilayerFrobInner G Dpos = 1 := by
    rw [multilayerFrobInner, Finset.sum_congr rfl fun l _ ↦ frobInner_eq_sum (G l) (Dpos l)]
    simp [hDpos_eq, G]
  have hval_neg : multilayerFrobInner G Dneg = -1 := by
    have hDneg_eq : ∀ l : Fin 1, Dneg l = fun _ _ ↦ -1 := by
      intro l; ext i j
      change -(Dpos l i j) = -1
      rw [hDpos_eq l]
    rw [multilayerFrobInner, Finset.sum_congr rfl fun l _ ↦ frobInner_eq_sum (G l) (Dneg l)]
    simp [hDneg_eq, G]
  exact ⟨hnorm_pos, hnorm_neg, hval_neg, hval_pos, by linarith⟩

/-- Genuine two-layer rectangular (`2 × 3` and `3 × 2`) witness showing that for a nonzero
multilayer gradient tuple `G`, the unsigned direction `D_pos^{(ℓ)} = (m_ℓ / n_ℓ) * S(G^{(ℓ)})`
strictly exceeds the feasible minimum `D_neg^{(ℓ)} = -(m_ℓ / n_ℓ) * S(G^{(ℓ)})`. -/
theorem erratum_multilayer_two_layer_counterexample :
    let m : Fin 2 → Type := fun l ↦ Fin (l.val + 2)
    let n : Fin 2 → Type := fun l ↦ Fin ((2 - l.val) + 1)
    let G : ∀ l : Fin 2, Matrix (m l) (n l) ℝ := fun l ↦
      match l with
      | ⟨0, _⟩ => Matrix.of ![![2, -1, 3], ![1, -4, -2]]
      | ⟨1, _⟩ => Matrix.of ![![-3, 1], ![2, 5], ![1, -2]]
    let Dpos : ∀ l : Fin 2, Matrix (m l) (n l) ℝ := fun l ↦ tacoDirection (G l)
    let Dneg : ∀ l : Fin 2, Matrix (m l) (n l) ℝ := fun l ↦ -tacoDirection (G l)
    multilayerNorm Dpos ≤ 1 ∧
      multilayerNorm Dneg ≤ 1 ∧
      0 < multilayerDualNorm G ∧
      multilayerFrobInner G Dpos = multilayerDualNorm G ∧
      multilayerFrobInner G Dneg = -multilayerDualNorm G ∧
      multilayerFrobInner G Dneg < multilayerFrobInner G Dpos := by
  intro m n G Dpos Dneg
  have hnorm_pos : multilayerNorm Dpos ≤ 1 :=
    Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
      tacoNorm_tacoDirectionWith_le rowIndexPick (G l)
  have hmin := multilayer_local_minimizer G
  have hval_pos : multilayerFrobInner G Dpos = multilayerDualNorm G := by
    rw [multilayerDualNorm_eq]
    exact Finset.sum_congr rfl fun l _ ↦ frobInner_tacoDirectionWith isArgmaxAbs_rowIndexPick (G l)
  have hG0_ne : G 0 ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 3)
    norm_num [G] at h00
  have hpos0 : 0 < tacoDualNorm (G 0) := by
    have hne : tacoDualNorm (G 0) ≠ 0 := mt (tacoDualNorm_eq_zero_iff (G 0)).mp hG0_ne
    exact lt_of_le_of_ne (tacoDualNorm_nonneg (G 0)) hne.symm
  have hdual_pos : 0 < multilayerDualNorm G := by
    rw [multilayerDualNorm_eq, Fin.sum_univ_two]
    exact add_pos_of_pos_of_nonneg hpos0 (tacoDualNorm_nonneg (G 1))
  exact ⟨hnorm_pos, hmin.1, hdual_pos, hval_pos, hmin.2.1, by linarith [hval_pos, hmin.2.1]⟩

/-- Simultaneous multilayer parameter update `W_{t+1}^{(ℓ)} = W_t^{(ℓ)} - η_t D_t^{(ℓ)}` with a
single shared scalar learning rate `η_t` across all layers and geometry scaling `(m_ℓ / n_ℓ)`
built into `D_t^{(ℓ)} = tacoDirection (G_t^{(ℓ)})`. -/
noncomputable def multilayerTacoStep {ι : Type*}
    {m n : ι → Type*} [∀ l, Fintype (m l)] [∀ l, Fintype (n l)]
    [∀ l, Nonempty (m l)] [∀ l, LinearOrder (m l)]
    (η : ℝ) (W G : ∀ l : ι, Matrix (m l) (n l) ℝ) (l : ι) : Matrix (m l) (n l) ℝ :=
  W l - η • tacoDirection (G l)

@[simp]
theorem multilayerTacoStep_apply {ι : Type*}
    {m n : ι → Type*} [∀ l, Fintype (m l)] [∀ l, Fintype (n l)]
    [∀ l, Nonempty (m l)] [∀ l, LinearOrder (m l)]
    (η : ℝ) (W G : ∀ l : ι, Matrix (m l) (n l) ℝ) (l : ι) :
    multilayerTacoStep η W G l = W l - η • tacoDirection (G l) :=
  rfl

end Multilayer

end Papers.arxiv_2610_02199

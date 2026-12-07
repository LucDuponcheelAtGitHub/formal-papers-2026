module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Anchored Multi-Index Universe and Cardinality Bounds (`arXiv:2609.36709`)

Formalizes the anchored polynomial multi-index universe $\Lambda_k$, the weighted model family
$\mathcal{S}$, and the combinatorial cardinality bounds from
`arXiv_supplement_renamed.tex` (`§A.4`):

- `polyLambda` and `polyLambdaFinset`: the finite multi-index universe $\Lambda$ (`eq:Lambda-def`)
  supporting the nonlinear polynomial least-squares class.
- `polyCalS`, `polyCalSFinset`, and `polyCalSSubspace`: the model index family $\mathcal{S}$
  (`eq:S-def`) and union of subspaces $\mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}}$.
- `subset_polyLambda_of_isAnchoredIndexSet`: every anchored index set $T$ of cardinality at most
  $K$ satisfies $T \subseteq \Lambda_K$ (Adcock 2022, Proposition 2.18).
- `log_exp_card_polyLambda_le`: logarithmic cardinality bound
  $\log(\mathrm{e} |\Lambda|) \le 4 \log^2(\mathrm{e} \lceil k \rceil) \le
  4 \log^2(2 \mathrm{e} k)$ for $k \ge 1$ (Adcock et al. 2025, Lemma 6.4).

## Source correspondence

Corresponds to `arXiv_supplement_renamed.tex` (`§A.4`, Eq.
`Lambda-def`, Eq. `S-def`, and the proofs of Lemmas `lem:alpha-bound-prob` and
`thm:poly-optimized-least-squares-hilbert`).
-/

namespace Papers.arxiv_2609_36709

public section

open scoped BigOperators
open Set

/-! ### 1. Lower/Anchored Multi-Index Universe `Λ_k` -/

section PolyLambda

/-- The finite anchored polynomial index universe
$\Lambda_k = \{ \bm{n} \in \mathcal{F} : \prod_{j < \lceil k \rceil} (n_j + 1) \le
\lceil k \rceil,\ n_j = 0 \text{ for all } j \ge \lceil k \rceil \}$ (`eq:Lambda-def`). -/
@[expose] def polyLambda (k : ℝ) : Set (ℕ →₀ ℕ) :=
  {n | (∀ j, Nat.ceil k ≤ j → n j = 0) ∧
    (∏ j ∈ Finset.range (Nat.ceil k), (n j + 1)) ≤ Nat.ceil k}

theorem polyLambda_def (k : ℝ) :
    polyLambda k =
      {n | (∀ j, Nat.ceil k ≤ j → n j = 0) ∧
        (∏ j ∈ Finset.range (Nat.ceil k), (n j + 1)) ≤ Nat.ceil k} := by rfl

theorem mem_polyLambda_iff {k : ℝ} {n : ℕ →₀ ℕ} :
    n ∈ polyLambda k ↔
      (∀ j, Nat.ceil k ≤ j → n j = 0) ∧
        (∏ j ∈ Finset.range (Nat.ceil k), (n j + 1)) ≤ Nat.ceil k := Iff.rfl

/-- For `k > 0`, the zero multi-index belongs to `polyLambda k`. -/
theorem zero_mem_polyLambda {k : ℝ} (hk : 0 < k) : (0 : ℕ →₀ ℕ) ∈ polyLambda k := by
  refine ⟨fun j _ ↦ rfl, ?_⟩
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Finset.prod_const_one]
  exact Nat.ceil_pos.mpr hk

/-- When `k ≤ 0`, `polyLambda k` is empty because `Nat.ceil k = 0`. -/
theorem polyLambda_eq_empty_of_nonpos {k : ℝ} (hk : k ≤ 0) : polyLambda k = ∅ := by
  ext n
  simp [mem_polyLambda_iff, Nat.ceil_eq_zero.mpr hk]

/-- Every coordinate of `n ∈ polyLambda k` is strictly bounded by `Nat.ceil k`. -/
theorem lt_ceil_of_mem_polyLambda {k : ℝ} {n : ℕ →₀ ℕ} (hn : n ∈ polyLambda k) (j : ℕ) :
    n j < Nat.ceil k := by
  have hpos : 0 < Nat.ceil k := by
    have h1 : 1 ≤ ∏ i ∈ Finset.range (Nat.ceil k), (n i + 1) :=
      Finset.one_le_prod fun _ _ ↦ Nat.succ_pos _
    exact h1.trans hn.2
  by_cases hj : j < Nat.ceil k
  · have hmem : j ∈ Finset.range (Nat.ceil k) := Finset.mem_range.mpr hj
    have hle : n j + 1 ≤ ∏ i ∈ Finset.range (Nat.ceil k), (n i + 1) := by
      have hfac := Finset.mul_prod_erase (Finset.range (Nat.ceil k)) (fun i ↦ n i + 1) hmem
      have hge : 1 ≤ ∏ i ∈ (Finset.range (Nat.ceil k)).erase j, (n i + 1) :=
        Finset.one_le_prod fun _ _ ↦ Nat.succ_pos _
      calc n j + 1
        _ = (n j + 1) * 1 := (mul_one _).symm
        _ ≤ (n j + 1) * ∏ i ∈ (Finset.range (Nat.ceil k)).erase j, (n i + 1) :=
            Nat.mul_le_mul_left _ hge
        _ = ∏ i ∈ Finset.range (Nat.ceil k), (n i + 1) := hfac
    exact hle.trans hn.2
  · rw [hn.1 j (Nat.le_of_not_lt hj)]
    exact hpos

/-- The support of any `n ∈ polyLambda k` lies inside `Finset.range (Nat.ceil k)`. -/
theorem support_subset_range_of_mem_polyLambda {k : ℝ} {n : ℕ →₀ ℕ} (hn : n ∈ polyLambda k) :
    n.support ⊆ Finset.range (Nat.ceil k) := by
  intro j hj
  rw [Finset.mem_range]
  by_contra hnot
  exact (Finsupp.mem_support_iff.mp hj) (hn.1 j (Nat.le_of_not_lt hnot))

theorem isLowerIndexSet_polyLambda (k : ℝ) : IsLowerIndexSet (polyLambda k) := by
  intro n hn m hmn
  refine ⟨fun j hj ↦ Nat.eq_zero_of_le_zero ((hmn j).trans_eq (hn.1 j hj)), ?_⟩
  refine (Finset.prod_le_prod fun j _ ↦ Nat.succ_le_succ (hmn j)).trans hn.2

theorem isAnchoredIndexSet_polyLambda (k : ℝ) : IsAnchoredIndexSet (polyLambda k) := by
  refine ⟨isLowerIndexSet_polyLambda k, fun j hj i hij ↦ ?_⟩
  have hceil : 2 ≤ Nat.ceil k := by
    have hj_lt : j < Nat.ceil k := by
      by_contra hnot
      have h0 : (Finsupp.single j 1 : ℕ →₀ ℕ) j = 0 := hj.1 j (Nat.le_of_not_lt hnot)
      simp at h0
    have hmem : j ∈ Finset.range (Nat.ceil k) := Finset.mem_range.mpr hj_lt
    have hfac := Finset.mul_prod_erase (Finset.range (Nat.ceil k))
      (fun l ↦ (Finsupp.single j 1 : ℕ →₀ ℕ) l + 1) hmem
    have hge : 1 ≤ ∏ l ∈ (Finset.range (Nat.ceil k)).erase j,
        ((Finsupp.single j 1 : ℕ →₀ ℕ) l + 1) :=
      Finset.one_le_prod fun _ _ ↦ Nat.succ_pos _
    have hjval : (Finsupp.single j 1 : ℕ →₀ ℕ) j + 1 = 2 := by simp
    have hle : 2 ≤ ∏ l ∈ Finset.range (Nat.ceil k), ((Finsupp.single j 1 : ℕ →₀ ℕ) l + 1) := by
      calc 2 = 2 * 1 := (mul_one 2).symm
        _ ≤ 2 * ∏ l ∈ (Finset.range (Nat.ceil k)).erase j,
            ((Finsupp.single j 1 : ℕ →₀ ℕ) l + 1) := Nat.mul_le_mul_left 2 hge
        _ = ∏ l ∈ Finset.range (Nat.ceil k), ((Finsupp.single j 1 : ℕ →₀ ℕ) l + 1) := by
            rw [← hjval]; exact hfac
    exact hle.trans hj.2
  have hj_lt : j < Nat.ceil k := by
    by_contra hnot
    have h0 : (Finsupp.single j 1 : ℕ →₀ ℕ) j = 0 := hj.1 j (Nat.le_of_not_lt hnot)
    simp at h0
  have hi_lt : i < Nat.ceil k := hij.trans_lt hj_lt
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · rw [Finsupp.single_apply]
    split_ifs with hil
    · omega
    · rfl
  · have hsub : ({i} : Finset ℕ) ⊆ Finset.range (Nat.ceil k) :=
      Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hi_lt)
    have hprod : ∏ l ∈ Finset.range (Nat.ceil k), ((Finsupp.single i 1 : ℕ →₀ ℕ) l + 1) = 2 := by
      rw [← Finset.prod_subset hsub]
      · simp
      · intro l _ hl
        rw [Finset.mem_singleton] at hl
        simp [Ne.symm hl]
    exact hprod.le.trans hceil

theorem polyLambda_mono {k₁ k₂ : ℝ} (hle : k₁ ≤ k₂) : polyLambda k₁ ⊆ polyLambda k₂ := by
  intro n hn
  have hceil : Nat.ceil k₁ ≤ Nat.ceil k₂ := Nat.ceil_mono hle
  refine ⟨fun j hj ↦ hn.1 j (hceil.trans hj), ?_⟩
  have hsub : Finset.range (Nat.ceil k₁) ⊆ Finset.range (Nat.ceil k₂) :=
    Finset.range_mono hceil
  rw [← Finset.prod_subset hsub]
  · exact hn.2.trans hceil
  · intro j _ hj
    rw [Finset.mem_range] at hj
    simp [hn.1 j (Nat.le_of_not_lt hj)]

/-- Finite-set realization of `polyLambda k` (`Λ_k`), built via `Finset.pi` and
`Finsupp.onFinset`. -/
noncomputable def polyLambdaFinset (k : ℝ) : Finset (ℕ →₀ ℕ) :=
  let s := Finset.range (Nat.ceil k)
  let raw := (s.pi fun _ ↦ s).image fun f ↦
    Finsupp.onFinset s (fun j ↦ if hj : j ∈ s then f j hj else 0) fun j hj ↦ by
      by_contra hnot
      simp [hnot] at hj
  raw.filter fun n ↦ (∏ j ∈ s, (n j + 1)) ≤ Nat.ceil k

@[simp] theorem mem_polyLambdaFinset_iff {k : ℝ} {n : ℕ →₀ ℕ} :
    n ∈ polyLambdaFinset k ↔ n ∈ polyLambda k := by
  dsimp only [polyLambdaFinset]
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, _, rfl⟩, hprod⟩
    refine ⟨fun j hj ↦ ?_, hprod⟩
    rw [Finsupp.onFinset_apply]
    split_ifs with hj'
    · exact absurd (Finset.mem_range.mp hj') (not_lt.mpr hj)
    · rfl
  · intro hn
    refine ⟨⟨fun j _ ↦ n j, Finset.mem_pi.mpr fun j _ ↦ ?_, ?_⟩, hn.2⟩
    · exact Finset.mem_range.mpr (lt_ceil_of_mem_polyLambda hn j)
    · ext j
      rw [Finsupp.onFinset_apply]
      split_ifs with hj
      · rfl
      · rw [Finset.mem_range] at hj
        exact (hn.1 j (Nat.le_of_not_lt hj)).symm

theorem coe_polyLambdaFinset (k : ℝ) :
    (polyLambdaFinset k : Set (ℕ →₀ ℕ)) = polyLambda k := by
  ext n
  exact mem_polyLambdaFinset_iff

theorem polyLambdaFinset_nonempty {k : ℝ} (hk : 0 < k) : (polyLambdaFinset k).Nonempty :=
  ⟨0, mem_polyLambdaFinset_iff.mpr (zero_mem_polyLambda hk)⟩

theorem nonempty_polyLambdaFinset {k : ℝ} (hk : 0 < k) : Nonempty (polyLambdaFinset k) :=
  ⟨⟨0, mem_polyLambdaFinset_iff.mpr (zero_mem_polyLambda hk)⟩⟩

private instance instNonemptyPolyLambdaFinset {k : ℝ} [hk : Fact (0 < k)] :
    Nonempty (polyLambdaFinset k) :=
  nonempty_polyLambdaFinset hk.out

theorem polyLambdaFinset_eq_empty_of_nonpos {k : ℝ} (hk : k ≤ 0) : polyLambdaFinset k = ∅ := by
  rw [← Finset.coe_eq_empty, coe_polyLambdaFinset, polyLambda_eq_empty_of_nonpos hk]

end PolyLambda

/-! ### 2. Model Index Family `𝒮` and Polynomial Subspace Union `𝒫_{𝒮; Ŷ}` -/

section ModelIndexFamily

/-- The model index family $\mathcal{S} = \{ S \subseteq \Lambda_k : |S|_{\bm{w}} \le k \}$
(`eq:S-def`). -/
@[expose] def polyCalS (w : (ℕ →₀ ℕ) → ℝ) (k : ℝ) : Set (Finset (ℕ →₀ ℕ)) :=
  {S | (∀ n ∈ S, n ∈ polyLambda k) ∧ weightedCard w S ≤ k}

theorem polyCalS_def (w : (ℕ →₀ ℕ) → ℝ) (k : ℝ) :
    polyCalS w k = {S | (∀ n ∈ S, n ∈ polyLambda k) ∧ weightedCard w S ≤ k} := by rfl

theorem mem_polyCalS_iff {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {S : Finset (ℕ →₀ ℕ)} :
    S ∈ polyCalS w k ↔ (∀ n ∈ S, n ∈ polyLambda k) ∧ weightedCard w S ≤ k := Iff.rfl

theorem empty_mem_polyCalS {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} (hk : 0 ≤ k) :
    ∅ ∈ polyCalS w k :=
  ⟨fun _ hn ↦ absurd hn (Finset.notMem_empty _), by simpa using hk⟩

/-- Finite-set realization of `polyCalS w k`. -/
noncomputable def polyCalSFinset (w : (ℕ →₀ ℕ) → ℝ) (k : ℝ) : Finset (Finset (ℕ →₀ ℕ)) := by
  classical
  exact (polyLambdaFinset k).powerset.filter fun S ↦ weightedCard w S ≤ k

@[simp] theorem mem_polyCalSFinset_iff {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {S : Finset (ℕ →₀ ℕ)} :
    S ∈ polyCalSFinset w k ↔ S ∈ polyCalS w k := by
  classical
  dsimp only [polyCalSFinset]
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
  simp only [mem_polyLambdaFinset_iff, mem_polyCalS_iff]

theorem coe_polyCalSFinset (w : (ℕ →₀ ℕ) → ℝ) (k : ℝ) :
    (polyCalSFinset w k : Set (Finset (ℕ →₀ ℕ))) = polyCalS w k := by
  ext S
  exact mem_polyCalSFinset_iff

theorem empty_mem_polyCalSFinset {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} (hk : 0 ≤ k) :
    ∅ ∈ polyCalSFinset w k :=
  mem_polyCalSFinset_iff.mpr (empty_mem_polyCalS hk)

/-- Nonlinear polynomial union $\mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}} =
\bigcup_{S \in \mathcal{S}} \mathcal{P}_{S; \hat{\mathcal{Y}}}$. -/
@[expose] def polyCalSSubspace {Y : Type*} [AddCommMonoid Y] [Module ℝ Y] (w : (ℕ →₀ ℕ) → ℝ)
    (k : ℝ) (Yhat : Set Y) : Set ((ℕ → ℝ) → Y) :=
  {P | ∃ S ∈ polyCalS w k, ∃ c : (ℕ →₀ ℕ) → Y,
    (∀ n ∈ S, c n ∈ Yhat) ∧ P = fun x ↦ ∑ n ∈ S, tensorLegPoly n x • c n}

theorem polyCalSSubspace_def {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (w : (ℕ →₀ ℕ) → ℝ) (k : ℝ) (Yhat : Set Y) :
    polyCalSSubspace w k Yhat =
      {P | ∃ S ∈ polyCalS w k, ∃ c : (ℕ →₀ ℕ) → Y,
        (∀ n ∈ S, c n ∈ Yhat) ∧ P = fun x ↦ ∑ n ∈ S, tensorLegPoly n x • c n} := by rfl

theorem mem_polyCalSSubspace_iff {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {Yhat : Set Y} {P : (ℕ → ℝ) → Y} :
    P ∈ polyCalSSubspace w k Yhat ↔
      ∃ S ∈ polyCalS w k, ∃ c : (ℕ →₀ ℕ) → Y,
        (∀ n ∈ S, c n ∈ Yhat) ∧ P = fun x ↦ ∑ n ∈ S, tensorLegPoly n x • c n := Iff.rfl

theorem zero_mem_polyCalSSubspace {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {Yhat : Set Y} (hk : 0 ≤ k) :
    (0 : (ℕ → ℝ) → Y) ∈ polyCalSSubspace w k Yhat := by
  refine ⟨∅, empty_mem_polyCalS hk, fun _ ↦ 0, fun _ hn ↦ absurd hn (Finset.notMem_empty _), ?_⟩
  ext x
  simp

theorem polyCalSSubspace_mono_set {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {Yhat₁ Yhat₂ : Set Y} (hsub : Yhat₁ ⊆ Yhat₂) :
    polyCalSSubspace w k Yhat₁ ⊆ polyCalSSubspace w k Yhat₂ := by
  rintro P ⟨S, hS, c, hc, hP⟩
  exact ⟨S, hS, c, fun n hn ↦ hsub (hc n hn), hP⟩

private lemma weightedCard_union_le_add (w : (ℕ →₀ ℕ) → ℝ) (S₁ S₂ : Finset (ℕ →₀ ℕ)) :
    weightedCard w (S₁ ∪ S₂) ≤ weightedCard w S₁ + weightedCard w S₂ := by
  classical
  simp only [weightedCard_def]
  have h := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := fun n ↦ w n ^ 2)
  have hnn : 0 ≤ ∑ n ∈ S₁ ∩ S₂, w n ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private lemma sub_sum_tensorLegPoly_eq {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (S₁ S₂ : Finset (ℕ →₀ ℕ)) (c₁ c₂ : (ℕ →₀ ℕ) → Y) :
    (fun x ↦ (∑ n ∈ S₁, tensorLegPoly n x • c₁ n) - ∑ n ∈ S₂, tensorLegPoly n x • c₂ n) =
      fun x ↦ ∑ n ∈ S₁ ∪ S₂, tensorLegPoly n x •
        ((if n ∈ S₁ then c₁ n else 0) - if n ∈ S₂ then c₂ n else 0) := by
  classical
  ext x
  have h1 : ∑ n ∈ S₁ ∪ S₂, tensorLegPoly n x • (if n ∈ S₁ then c₁ n else 0) =
      ∑ n ∈ S₁, tensorLegPoly n x • c₁ n := by
    rw [← Finset.sum_subset Finset.subset_union_left]
    · refine Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    · intro n _ hn
      simp [hn]
  have h2 : ∑ n ∈ S₁ ∪ S₂, tensorLegPoly n x • (if n ∈ S₂ then c₂ n else 0) =
      ∑ n ∈ S₂, tensorLegPoly n x • c₂ n := by
    rw [← Finset.sum_subset Finset.subset_union_right]
    · refine Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    · intro n _ hn
      simp [hn]
  rw [← h1, ← h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_sub]

/-- Difference of two polynomials from `polyCalSSubspace w k Yhat₁` and
`polyCalSSubspace w k Yhat₂` lies in `polySubspace S' Y` for some `S' ⊆ polyLambdaFinset k` with
`|S'|_w ≤ 2k`. -/
theorem sub_mem_polySubspace_of_mem_polyCalSSubspace {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {Yhat₁ Yhat₂ : Set Y} {P₁ P₂ : (ℕ → ℝ) → Y}
    (hP₁ : P₁ ∈ polyCalSSubspace w k Yhat₁) (hP₂ : P₂ ∈ polyCalSSubspace w k Yhat₂) :
    ∃ S' ⊆ polyLambdaFinset k, weightedCard w S' ≤ 2 * k ∧ P₁ - P₂ ∈ polySubspace S' Y := by
  classical
  obtain ⟨S₁, hS₁, c₁, _, rfl⟩ := hP₁
  obtain ⟨S₂, hS₂, c₂, _, rfl⟩ := hP₂
  refine ⟨S₁ ∪ S₂, Finset.union_subset ?_ ?_, ?_, ?_⟩
  · intro n hn; exact mem_polyLambdaFinset_iff.mpr (hS₁.1 n hn)
  · intro n hn; exact mem_polyLambdaFinset_iff.mpr (hS₂.1 n hn)
  · exact (weightedCard_union_le_add w S₁ S₂).trans (by linarith [hS₁.2, hS₂.2])
  · refine ⟨fun n ↦ (if n ∈ S₁ then c₁ n else 0) - if n ∈ S₂ then c₂ n else 0, ?_⟩
    exact sub_sum_tensorLegPoly_eq S₁ S₂ c₁ c₂

/-- For `P₁, P₂ ∈ polyCalSSubspace w k Yhat`, `P₁ - P₂ ∈ polySubspace S' Y` for some
`S' ⊆ polyLambdaFinset k` with `weightedCard w S' ≤ 2 * k`. -/
theorem sub_mem_polyCalSSubspace_double {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {Yhat : Set Y} {P₁ P₂ : (ℕ → ℝ) → Y}
    (hP₁ : P₁ ∈ polyCalSSubspace w k Yhat) (hP₂ : P₂ ∈ polyCalSSubspace w k Yhat) :
    ∃ S' ⊆ polyLambdaFinset k, weightedCard w S' ≤ 2 * k ∧ P₁ - P₂ ∈ polySubspace S' Y :=
  sub_mem_polySubspace_of_mem_polyCalSSubspace hP₁ hP₂

/-- Submodule refinement of `sub_mem_polyCalSSubspace_double`: when `Yhat : Submodule ℝ Y`, the
difference `P₁ - P₂` admits coefficients in `Yhat` over `S' ⊆ polyLambdaFinset k` with
`weightedCard w S' ≤ 2 * k`. -/
theorem sub_mem_polyCalSSubspace_double_coeffs {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} (Yhat : Submodule ℝ Y) {P₁ P₂ : (ℕ → ℝ) → Y}
    (hP₁ : P₁ ∈ polyCalSSubspace w k (Yhat : Set Y))
    (hP₂ : P₂ ∈ polyCalSSubspace w k (Yhat : Set Y)) :
    ∃ S' ⊆ polyLambdaFinset k, weightedCard w S' ≤ 2 * k ∧
      ∃ c : (ℕ →₀ ℕ) → Y, (∀ n ∈ S', c n ∈ Yhat) ∧
        P₁ - P₂ = fun x ↦ ∑ n ∈ S', tensorLegPoly n x • c n := by
  classical
  obtain ⟨S₁, hS₁, c₁, hc₁, rfl⟩ := hP₁
  obtain ⟨S₂, hS₂, c₂, hc₂, rfl⟩ := hP₂
  refine ⟨S₁ ∪ S₂, Finset.union_subset ?_ ?_, ?_, ?_⟩
  · intro n hn; exact mem_polyLambdaFinset_iff.mpr (hS₁.1 n hn)
  · intro n hn; exact mem_polyLambdaFinset_iff.mpr (hS₂.1 n hn)
  · exact (weightedCard_union_le_add w S₁ S₂).trans (by linarith [hS₁.2, hS₂.2])
  · refine ⟨fun n ↦ (if n ∈ S₁ then c₁ n else 0) - if n ∈ S₂ then c₂ n else 0, ?_, ?_⟩
    · intro n _
      refine Yhat.sub_mem ?_ ?_
      · split_ifs with hn1
        · exact hc₁ n hn1
        · exact Yhat.zero_mem
      · split_ifs with hn2
        · exact hc₂ n hn2
        · exact Yhat.zero_mem
    · exact sub_sum_tensorLegPoly_eq S₁ S₂ c₁ c₂

end ModelIndexFamily

/-! ### 3. Anchored Index Sets Lie in `Λ_K` (Adcock 2022, Proposition 2.18) -/

section AnchoredContainment

private lemma single_one_le_of_ne_zero {n : ℕ →₀ ℕ} {j : ℕ} (hnj : n j ≠ 0) :
    Finsupp.single j 1 ≤ n := by
  intro i
  rw [Finsupp.single_apply]
  split_ifs with hji
  · subst hji; exact Nat.pos_of_ne_zero hnj
  · exact Nat.zero_le _

/-- **Adcock (2022), Proposition 2.18**: every anchored multi-index set $T$ of cardinality at most
$K$ satisfies $n_j = 0$ for all $j \ge K$ and $\prod_{j < K} (n_j + 1) \le K$ for all
$\bm{n} \in T$. -/
theorem subset_polyLambda_of_isAnchoredIndexSet {K : ℕ} {T : Finset (ℕ →₀ ℕ)}
    (hT : IsAnchoredIndexSet (T : Set (ℕ →₀ ℕ))) (hcard : T.card ≤ K) :
    ∀ n ∈ T, (∀ j, K ≤ j → n j = 0) ∧ (∏ j ∈ Finset.range K, (n j + 1)) ≤ K := by
  classical
  intro n hn
  have hzero : ∀ j, K ≤ j → n j = 0 := by
    intro j hj
    by_contra hnj
    have hsingle : Finsupp.single j 1 ∈ T :=
      hT.1 n hn (Finsupp.single j 1) (single_one_le_of_ne_zero hnj)
    have hsub : (Finset.range (j + 1)).image (fun i ↦ Finsupp.single i (1 : ℕ)) ⊆ T := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨i, hi, rfl⟩ := hm
      exact hT.2 j hsingle i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hinj : Function.Injective (fun i : ℕ ↦ Finsupp.single i (1 : ℕ)) :=
      Finsupp.single_left_injective Nat.one_ne_zero
    have hle_card : j + 1 ≤ T.card := by
      calc j + 1 = (Finset.range (j + 1)).card := (Finset.card_range _).symm
        _ = ((Finset.range (j + 1)).image (fun i ↦ Finsupp.single i (1 : ℕ))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ T.card := Finset.card_le_card hsub
    omega
  refine ⟨hzero, ?_⟩
  have hsupp_sub : n.support ⊆ Finset.range K := by
    intro j hj
    rw [Finset.mem_range]
    by_contra hnot
    exact (Finsupp.mem_support_iff.mp hj) (hzero j (Nat.le_of_not_lt hnot))
  have hprod_eq : ∏ j ∈ Finset.range K, (n j + 1) = ∏ j ∈ n.support, (n j + 1) := by
    rw [← Finset.prod_subset hsupp_sub]
    intro j _ hj
    simp [Finsupp.notMem_support_iff.mp hj]
  rw [hprod_eq]
  let φ : ((j : n.support) → Fin (n j + 1)) → (ℕ →₀ ℕ) := fun f ↦
    Finsupp.onFinset n.support (fun j ↦ if hj : j ∈ n.support then (f ⟨j, hj⟩).1 else 0)
      fun j hj ↦ by by_contra hnot; simp [hnot] at hj
  have hφ_inj : Function.Injective φ := by
    intro f g hfg
    funext ⟨j, hj⟩
    have hval : (φ f) j = (φ g) j := congrArg (fun m ↦ m j) hfg
    dsimp only [φ] at hval
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply] at hval
    split_ifs at hval
    exact Fin.ext hval
  have hφ_mem : Finset.univ.image φ ⊆ T := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨f, _, rfl⟩ := hm
    refine hT.1 n hn (φ f) fun j ↦ ?_
    dsimp only [φ]
    rw [Finsupp.onFinset_apply]
    split_ifs with hj
    · exact Nat.lt_succ_iff.mp (f ⟨j, hj⟩).isLt
    · exact Nat.zero_le _
  have hcard_box : ∏ j ∈ n.support, (n j + 1) =
      Fintype.card ((j : n.support) → Fin (n j + 1)) := by
    rw [Fintype.card_pi]
    simp_rw [Fintype.card_fin]
    exact (Finset.prod_coe_sort n.support fun j ↦ n j + 1).symm
  rw [hcard_box, ← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hφ_inj]
  exact (Finset.card_le_card hφ_mem).trans hcard

theorem subset_polyLambda_of_isAnchoredIndexSet_ceil {k : ℝ} {T : Finset (ℕ →₀ ℕ)}
    (hT : IsAnchoredIndexSet (T : Set (ℕ →₀ ℕ))) (hcard : T.card ≤ Nat.ceil k) :
    (T : Set (ℕ →₀ ℕ)) ⊆ polyLambda k := fun n hn ↦
  subset_polyLambda_of_isAnchoredIndexSet hT hcard n hn

theorem subset_polyLambdaFinset_of_isAnchoredIndexSet {k : ℝ} {T : Finset (ℕ →₀ ℕ)}
    (hT : IsAnchoredIndexSet (T : Set (ℕ →₀ ℕ))) (hcard : T.card ≤ Nat.ceil k) :
    T ⊆ polyLambdaFinset k := fun n hn ↦
  mem_polyLambdaFinset_iff.mpr (subset_polyLambda_of_isAnchoredIndexSet hT hcard n hn)

end AnchoredContainment

/-! ### 4. Logarithmic Cardinality Bound for `Λ_k` (Adcock et al. 2025, Lemma 6.4) -/

section CardinalityBounds

theorem polyLambdaFinset_eq_singleton_of_ceil_eq_one {k : ℝ} (hk : Nat.ceil k = 1) :
    polyLambdaFinset k = {0} := by
  ext n
  rw [Finset.mem_singleton, mem_polyLambdaFinset_iff, mem_polyLambda_iff, hk]
  constructor
  · rintro ⟨hzero, hprod⟩
    ext j
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hj : j = 0
    · subst hj
      rw [Finset.range_one, Finset.prod_singleton] at hprod
      omega
    · exact hzero j (Nat.one_le_iff_ne_zero.mpr hj)
  · rintro rfl
    refine ⟨fun _ _ ↦ rfl, ?_⟩
    simp

theorem card_polyLambdaFinset_eq_one_of_ceil_eq_one {k : ℝ} (hk : Nat.ceil k = 1) :
    (polyLambdaFinset k).card = 1 := by
  rw [polyLambdaFinset_eq_singleton_of_ceil_eq_one hk, Finset.card_singleton]

theorem card_polyLambdaFinset_le_one_of_ceil_eq_one {k : ℝ} (hk : Nat.ceil k = 1) :
    (polyLambdaFinset k).card ≤ 1 :=
  (card_polyLambdaFinset_eq_one_of_ceil_eq_one hk).le

/-- Combinatorial upper bound $|\Lambda_k| \le (\lceil k \rceil^2 + 1)^{\lfloor \log_2 \lceil k
\rceil \rfloor}$ for all $k \in \mathbb{R}$. -/
theorem card_polyLambdaFinset_le (k : ℝ) :
    (polyLambdaFinset k).card ≤ (Nat.ceil k ^ 2 + 1) ^ Nat.log 2 (Nat.ceil k) := by
  classical
  set K := Nat.ceil k
  set M := Nat.log 2 K
  have hsupp_card : ∀ n ∈ polyLambdaFinset k, n.support.card ≤ M := by
    intro n hn
    rw [mem_polyLambdaFinset_iff] at hn
    have hsub := support_subset_range_of_mem_polyLambda hn
    have hprod_eq : ∏ j ∈ Finset.range K, (n j + 1) = ∏ j ∈ n.support, (n j + 1) := by
      rw [← Finset.prod_subset hsub]
      intro j _ hj
      simp [Finsupp.notMem_support_iff.mp hj]
    have hpow : 2 ^ n.support.card ≤ K := by
      calc 2 ^ n.support.card
        _ = ∏ _ ∈ n.support, 2 := (Finset.prod_const _).symm
        _ ≤ ∏ j ∈ n.support, (n j + 1) := by
            refine Finset.prod_le_prod fun j hj ↦ ?_
            exact Nat.succ_le_succ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
        _ = ∏ j ∈ Finset.range K, (n j + 1) := hprod_eq.symm
        _ ≤ K := hn.2
    exact Nat.le_log_of_pow_le (by omega) hpow
  let enc : (ℕ →₀ ℕ) → (Fin M → Option (Fin K × Fin K)) := fun n i ↦
    if h : n ∈ polyLambdaFinset k ∧ i.1 < n.support.card then
      let j : ℕ := (n.support.equivFin.symm ⟨i.1, h.2⟩).1
      let hj_lt : j < K := Finset.mem_range.mp
        (support_subset_range_of_mem_polyLambda (mem_polyLambdaFinset_iff.mp h.1)
          (n.support.equivFin.symm ⟨i.1, h.2⟩).2)
      let hv_lt : n j < K := lt_ceil_of_mem_polyLambda (mem_polyLambdaFinset_iff.mp h.1) j
      some (⟨j, hj_lt⟩, ⟨n j, hv_lt⟩)
    else
      none
  have henc_inj : Set.InjOn enc (polyLambdaFinset k : Set (ℕ →₀ ℕ)) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have henc_spec : ∀ n, n ∈ polyLambdaFinset k → ∀ (j : ℕ), n j ≠ 0 →
        ∃ (i : Fin M) (a b : Fin K), enc n i = some (a, b) ∧ a.1 = j ∧ b.1 = n j := by
      intro n hn j hnj
      have hj_supp : j ∈ n.support := Finsupp.mem_support_iff.mpr hnj
      let i_sub := n.support.equivFin ⟨j, hj_supp⟩
      have hi_lt : i_sub.1 < M := i_sub.isLt.trans_le (hsupp_card n hn)
      refine ⟨⟨i_sub.1, hi_lt⟩, ?_⟩
      have hsymm : n.support.equivFin.symm ⟨i_sub.1, i_sub.isLt⟩ = ⟨j, hj_supp⟩ := by
        simp [i_sub]
      dsimp only [enc]
      split_ifs with hcond
      · refine ⟨⟨(n.support.equivFin.symm ⟨i_sub.1, hcond.2⟩).1, _⟩,
          ⟨n (n.support.equivFin.symm ⟨i_sub.1, hcond.2⟩).1, _⟩, rfl, ?_, ?_⟩
        · simp [hsymm]
        · simp [hsymm]
      · exact absurd ⟨hn, i_sub.isLt⟩ hcond
    have henc_val : ∀ n, n ∈ polyLambdaFinset k → ∀ (i : Fin M) (a b : Fin K),
        enc n i = some (a, b) → n a.1 = b.1 := by
      intro n _ i a b hab
      dsimp only [enc] at hab
      split_ifs at hab with hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at hab
      obtain ⟨ha, hb⟩ := hab
      have ha1 : a.1 = (n.support.equivFin.symm ⟨i.1, hcond.2⟩).1 := congrArg Fin.val ha.symm
      have hb1 : b.1 = n (n.support.equivFin.symm ⟨i.1, hcond.2⟩).1 := congrArg Fin.val hb.symm
      rw [ha1, hb1]
    ext j
    by_cases hj1 : n₁ j = 0
    · by_cases hj2 : n₂ j = 0
      · rw [hj1, hj2]
      · obtain ⟨i, a, b, hi2, ha, hb⟩ := henc_spec n₂ hn₂ j hj2
        have hi1 : enc n₁ i = some (a, b) := by rw [heq]; exact hi2
        have h1val := henc_val n₁ hn₁ i a b hi1
        have h0 : n₂ j = 0 := by rw [← hb, ← h1val, ha, hj1]
        exact absurd h0 hj2
    · obtain ⟨i, a, b, hi1, ha, hb⟩ := henc_spec n₁ hn₁ j hj1
      have hi2 : enc n₂ i = some (a, b) := by rw [← heq]; exact hi1
      have h2val := henc_val n₂ hn₂ i a b hi2
      rw [← hb, ← h2val, ha]
  have hcard_le : (polyLambdaFinset k).card ≤
      (Finset.univ : Finset (Fin M → Option (Fin K × Fin K))).card :=
    Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) henc_inj
  have hcard_eq : (Finset.univ : Finset (Fin M → Option (Fin K × Fin K))).card =
      (K ^ 2 + 1) ^ M := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
      Fintype.card_prod, Fintype.card_fin, sq]
  exact hcard_le.trans_eq hcard_eq

/-- **Adcock et al. (2025), Lemma 6.4**: for $k \ge 1$,
$\log(\mathrm{e} |\Lambda_k|) \le 4 \log^2(\mathrm{e} \lceil k \rceil)$. -/
theorem log_exp_card_polyLambda_le {k : ℝ} (hk : 1 ≤ k) :
    Real.log (Real.exp 1 * (polyLambdaFinset k).card) ≤
      4 * (Real.log (Real.exp 1 * (Nat.ceil k : ℝ))) ^ 2 := by
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have hceil_ge1 : 1 ≤ Nat.ceil k := Nat.one_le_ceil_iff.mpr hk_pos
  rcases Nat.eq_or_lt_of_le hceil_ge1 with h1 | hgt1
  · have hceil1 : Nat.ceil k = 1 := h1.symm
    rw [card_polyLambdaFinset_eq_one_of_ceil_eq_one hceil1, hceil1]
    simp only [Nat.cast_one, mul_one, Real.log_exp]
    norm_num
  · have hceil2 : 2 ≤ Nat.ceil k := hgt1
    set K : ℕ := Nat.ceil k
    set M : ℕ := Nat.log 2 K
    have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hceil2
    have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
    have hcard_pos : 0 < (polyLambdaFinset k).card :=
      Finset.card_pos.mpr (polyLambdaFinset_nonempty hk_pos)
    have hcard_real_pos : (0 : ℝ) < ((polyLambdaFinset k).card : ℝ) := by exact_mod_cast hcard_pos
    have hcard_le : ((polyLambdaFinset k).card : ℝ) ≤ ((K : ℝ) ^ 2 + 1) ^ M := by
      exact_mod_cast card_polyLambdaFinset_le k
    have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 + 1 := by positivity
    have hlog1 : Real.log (Real.exp 1 * (polyLambdaFinset k).card) ≤
        1 + (M : ℝ) * Real.log ((K : ℝ) ^ 2 + 1) := by
      have hmul : Real.exp 1 * ((polyLambdaFinset k).card : ℝ) ≤
          Real.exp 1 * ((K : ℝ) ^ 2 + 1) ^ M :=
        mul_le_mul_of_nonneg_left hcard_le (Real.exp_pos 1).le
      have h1 := Real.log_le_log (mul_pos (Real.exp_pos 1) hcard_real_pos) hmul
      rw [Real.log_mul (Real.exp_ne_zero 1) (pow_ne_zero M hK2_pos.ne'),
        Real.log_exp, Real.log_pow] at h1
      exact h1
    have hM_le : (M : ℝ) ≤ Real.log (K : ℝ) / Real.log 2 := by
      have hpow_nat : 2 ^ M ≤ K := Nat.pow_log_le_self 2 (by omega : K ≠ 0)
      have hpow_real : (2 : ℝ) ^ M ≤ (K : ℝ) := by exact_mod_cast hpow_nat
      have hlog_pow := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) M) hpow_real
      rw [Real.log_pow] at hlog_pow
      exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog_pow
    have hlogK2_le : Real.log ((K : ℝ) ^ 2 + 1) ≤ 1 + 2 * Real.log (K : ℝ) := by
      have h1_le_K2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hbound : (K : ℝ) ^ 2 + 1 ≤ Real.exp 1 * (K : ℝ) ^ 2 := by nlinarith
      have hle := Real.log_le_log hK2_pos hbound
      rw [Real.log_mul (Real.exp_ne_zero 1) (pow_ne_zero 2 hK_pos.ne'),
        Real.log_exp, Real.log_pow] at hle
      simpa using hle
    have hlog2_inv : 1 / Real.log 2 ≤ 2 := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr (by linarith)
    set L : ℝ := Real.log (K : ℝ)
    have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
    have hlogK2_nn : 0 ≤ Real.log ((K : ℝ) ^ 2 + 1) :=
      Real.log_nonneg (by nlinarith)
    have h12L_nn : 0 ≤ 1 + 2 * L := by linarith
    have hprod_le : (M : ℝ) * Real.log ((K : ℝ) ^ 2 + 1) ≤
        (L / Real.log 2) * (1 + 2 * L) :=
      mul_le_mul hM_le hlogK2_le hlogK2_nn (div_nonneg hL_nn (Real.log_nonneg (by norm_num)))
    have hdiv_le : (L / Real.log 2) * (1 + 2 * L) ≤ 2 * (L * (1 + 2 * L)) := by
      rw [div_eq_mul_inv, mul_comm L (Real.log 2)⁻¹, mul_assoc]
      have hmul_nn : 0 ≤ L * (1 + 2 * L) := mul_nonneg hL_nn h12L_nn
      simpa [one_div] using mul_le_mul_of_nonneg_right hlog2_inv hmul_nn
    have hexp_K : 1 + L = Real.log (Real.exp 1 * (K : ℝ)) := by
      rw [Real.log_mul (Real.exp_ne_zero 1) hK_pos.ne', Real.log_exp]
    have hquad : 1 + 2 * (L * (1 + 2 * L)) ≤ 4 * (1 + L) ^ 2 := by nlinarith
    rw [← hexp_K]
    linarith [hlog1, hprod_le, hdiv_le, hquad]

/-- Corollary of `log_exp_card_polyLambda_le`: for $k \ge 1$,
$\log(\mathrm{e} |\Lambda_k|) \le 4 \log^2(2 \mathrm{e} k)$. -/
theorem log_exp_card_polyLambda_le_two_mul {k : ℝ} (hk : 1 ≤ k) :
    Real.log (Real.exp 1 * (polyLambdaFinset k).card) ≤
      4 * (Real.log (2 * Real.exp 1 * k)) ^ 2 := by
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have hceil_ge1 : (1 : ℝ) ≤ (Nat.ceil k : ℝ) := by exact_mod_cast Nat.one_le_ceil_iff.mpr hk_pos
  have hceil_lt : (Nat.ceil k : ℝ) < k + 1 := Nat.ceil_lt_add_one hk_pos.le
  have hceil_le : (Nat.ceil k : ℝ) ≤ 2 * k := by linarith
  have hexp_ge1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have harg_ge1 : 1 ≤ Real.exp 1 * (Nat.ceil k : ℝ) := by nlinarith
  have harg_le : Real.exp 1 * (Nat.ceil k : ℝ) ≤ 2 * Real.exp 1 * k := by
    calc Real.exp 1 * (Nat.ceil k : ℝ)
      _ ≤ Real.exp 1 * (2 * k) := mul_le_mul_of_nonneg_left hceil_le (Real.exp_pos 1).le
      _ = 2 * Real.exp 1 * k := by ring
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (Nat.ceil k : ℝ)) := Real.log_nonneg harg_ge1
  have hlog_le : Real.log (Real.exp 1 * (Nat.ceil k : ℝ)) ≤ Real.log (2 * Real.exp 1 * k) :=
    Real.log_le_log (by positivity) harg_le
  have hsq : (Real.log (Real.exp 1 * (Nat.ceil k : ℝ))) ^ 2 ≤
      (Real.log (2 * Real.exp 1 * k)) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog_le 2
  exact (log_exp_card_polyLambda_le hk).trans (by linarith)

end CardinalityBounds

end

end Papers.arxiv_2609_36709

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.RandomSumsetsFinite

/-!
# Strategy Criteria, `0`–`1` Laws, Deterministic Specialization, and Binary Sumset Separation

This module formalizes the strategy definitions (`IsBCStrategy`, `IsOplusStrategy`,
`IsPlusStrategy`), the exact strategy characterizations and `0`–`1` laws for `B + C`, `B ⊕ B`,
and `B + B` (`thm_strategy`, `thm_strategy2`), the deterministic `0`–`1` indicator specialization
(`p = 1_D`), and the binary sumset example separating `B ⊕ B` from `B + B` (`ex_oplus`) from
Section 12 (`sections/integers_B.tex`) of Shisheng Li and Yong Su,
*Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`):

* **Strategy definitions (`IsBCStrategy`, `IsOplusStrategy`, `IsPlusStrategy`)**: families of
  finite subsets (or pairs of finite subsets) of `posNatSet` (`ℕ_{≥ 1}`) rooted at `(∅, ∅)` or
  `∅` along which candidate extension weights `w_U(x)` (or `w*_U(x) = p_{2x} w_U(x)`) have
  divergent series.
* **Exact `BC`-strategy criterion (`thm_strategy`)**: `P_p(E_{BC}) ∈ {0, 1}`, and
  `P_p(E_{BC}) = 1` if and only if `p` admits a `BC`-strategy.
* **Exact `⊕`- and `+`-strategy criteria (`thm_strategy2`, `thm_strategy2_oplus`,
  `thm_strategy2_plus`)**: `P_p(E_⊕) ∈ {0, 1}` with `P_p(E_⊕) = 1 ↔ ∃ S, IsOplusStrategy p S`,
  and `P_p(E_+) ∈ {0, 1}` with `P_p(E_+) = 1 ↔ ∃ S, IsPlusStrategy p S`.
* **Deterministic specialization & binary separation (`strategy_deterministic`,
  `strategy_deterministic_oplus`, `strategy_deterministic_plus`, `ex_oplus`)**: for `p = 1_D`
  (`indP D`), existence of a strategy is equivalent to `D` containing the corresponding infinite
  sumset configuration, and `D = {2^i + 2^j : 0 ≤ i < j}` (`twoBitSumSet`) contains `B ⊕ B` for
  `B = {2^i : i ≥ 0}` while containing no `B + B` for any infinite `B`.

## Main declarations

* `Papers.arxiv_2610_39637.candX`, `Papers.arxiv_2610_39637.candY`,
  `Papers.arxiv_2610_39637.candSingle`, `Papers.arxiv_2610_39637.weightSum`,
  `Papers.arxiv_2610_39637.weightStar`: strategy extension sets and weighted series.
* `Papers.arxiv_2610_39637.IsBCStrategy`, `Papers.arxiv_2610_39637.IsSingleStrategy`,
  `Papers.arxiv_2610_39637.IsOplusStrategy`, `Papers.arxiv_2610_39637.IsPlusStrategy`:
  strategy predicates for `B + C`, `B ⊕ B`, and `B + B`.
* `Papers.arxiv_2610_39637.thm_strategy`, `Papers.arxiv_2610_39637.thm_strategy_ae`:
  exact `0`–`1` law and `BC`-strategy criterion for `E_{BC}`.
* `Papers.arxiv_2610_39637.thm_strategy2`, `Papers.arxiv_2610_39637.thm_strategy2_oplus`,
  `Papers.arxiv_2610_39637.thm_strategy2_plus`: exact `0`–`1` laws and strategy criteria for
  `E_⊕` and `E_+`.
* `Papers.arxiv_2610_39637.indP`, `Papers.arxiv_2610_39637.strategy_deterministic`,
  `Papers.arxiv_2610_39637.strategy_deterministic_oplus`,
  `Papers.arxiv_2610_39637.strategy_deterministic_plus`: deterministic specialization `p = 1_D`.
* `Papers.arxiv_2610_39637.twoBitSumSet`, `Papers.arxiv_2610_39637.ex_oplus`: separation of
  `B ⊕ B` and `B + B`.

## Source correspondence

* `sections/integers_B.tex`:
  * Definition 12.4 (lines 636–651): `IsBCStrategy`, `IsOplusStrategy`, `IsPlusStrategy`.
  * Theorem 12.5 (lines 653–657, 756–782): `thm_strategy`, `thm_strategy_ae`.
  * Theorem 12.6 (lines 659–663, 784–794): `thm_strategy2`, `thm_strategy2_oplus`,
    `thm_strategy2_plus`.
  * Deterministic case (lines 665–668, 796–801): `strategy_deterministic`,
    `strategy_deterministic_oplus`, `strategy_deterministic_plus`.
  * Example 12.10 (lines 803–812): `twoBitSumSet`, `ex_oplus`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Divergent Series Helpers and Strategy Definitions -/

section StrategyDefs

/-- Divergent indicator series: if `f x ≥ c > 0` on an infinite set `s ⊆ ℕ`, then
`∑' x, s.indicator f x = ∞`. -/
theorem tsum_indicator_eq_top {s : Set ℕ} (hs : s.Infinite) {f : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : c ≠ 0) (hf : ∀ x ∈ s, c ≤ f x) :
    ∑' x : ℕ, s.indicator f x = ∞ := by
  rw [← _root_.tsum_subtype]
  have : Infinite s := hs.to_subtype
  refine top_le_iff.mp ?_
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := s) hc]
  exact Summable.tsum_le_tsum (fun x ↦ hf x x.2) CompleteLattice.summable CompleteLattice.summable

private lemma tsum_indicator_mono {s t : Set ℕ} (h : s ⊆ t) (f : ℕ → ℝ≥0∞) :
    ∑' x : ℕ, s.indicator f x ≤ ∑' x : ℕ, t.indicator f x :=
  Summable.tsum_le_tsum (fun _ ↦ Set.indicator_le_indicator_of_subset h (fun _ ↦ bot_le) _)
    CompleteLattice.summable CompleteLattice.summable

/-- Removing finitely many elements from the support of a `[0, 1]`-valued divergent series leaves
the series divergent. -/
theorem tsum_indicator_sdiff_eq_top {s : Set ℕ} {f : ℕ → ℝ≥0∞} (hf : ∀ x : ℕ, f x ≤ 1)
    (h : ∑' x : ℕ, s.indicator f x = ∞) (V : Finset ℕ) :
    ∑' x : ℕ, (s \ (V : Set ℕ)).indicator f x = ∞ := by
  by_contra hc
  have h1 : ∀ x : ℕ, s.indicator f x ≤
      (s \ (V : Set ℕ)).indicator f x + (V : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) x := by
    intro x
    by_cases hx : x ∈ s <;> by_cases hv : x ∈ (V : Set ℕ) <;> simp [hx, hv, hf x]
  have h2 : ∑' x : ℕ, (V : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) x ≠ ∞ := by
    rw [← _root_.tsum_subtype]
    simp
  have hle : ∑' x : ℕ, s.indicator f x ≤
      (∑' x : ℕ, (s \ (V : Set ℕ)).indicator f x) +
        ∑' x : ℕ, (V : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) x := by
    refine (Summable.tsum_le_tsum h1 CompleteLattice.summable CompleteLattice.summable).trans_eq ?_
    exact Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
  rw [h] at hle
  exact (ENNReal.add_ne_top.mpr ⟨hc, h2⟩) (top_le_iff.mp hle)

/-- Weighted candidate series `∑_{x ∈ X} w_U(x)` for `U : Finset ℕ` and `X : Set ℕ`. -/
noncomputable def weightSum (p : ℕ → unitInterval) (U : Finset ℕ) (X : Set ℕ) : ℝ≥0∞ :=
  ∑' x : ℕ, X.indicator (weightPos p U) x

lemma weightSum_def (p : ℕ → unitInterval) (U : Finset ℕ) (X : Set ℕ) :
    weightSum p U X = ∑' x : ℕ, X.indicator (weightPos p U) x := by
  rfl

/-- Monotonicity of `weightSum p U X` in the candidate set `X`. -/
theorem weightSum_mono (p : ℕ → unitInterval) (U : Finset ℕ) {X Y : Set ℕ} (h : X ⊆ Y) :
    weightSum p U X ≤ weightSum p U Y := by
  rw [weightSum_def, weightSum_def]
  exact tsum_indicator_mono h (weightPos p U)

/-- Candidate right-extensions `X_S(U, V) = {x ∈ ℕ_{≥ 1} \ V : (U, V ∪ {x}) ∈ S}`. -/
def candX (S : Set (Finset ℕ × Finset ℕ)) (U V : Finset ℕ) : Set ℕ :=
  {x : ℕ | x ∈ posNatSet ∧ x ∉ V ∧ (U, insert x V) ∈ S}

@[simp, grind =]
lemma mem_candX_iff {S : Set (Finset ℕ × Finset ℕ)} {U V : Finset ℕ} {x : ℕ} :
    x ∈ candX S U V ↔ x ∈ posNatSet ∧ x ∉ V ∧ (U, insert x V) ∈ S := by
  rfl

/-- Candidate left-extensions `Y_S(U, V) = {y ∈ ℕ_{≥ 1} \ U : (U ∪ {y}, V) ∈ S}`. -/
def candY (S : Set (Finset ℕ × Finset ℕ)) (U V : Finset ℕ) : Set ℕ :=
  {y : ℕ | y ∈ posNatSet ∧ y ∉ U ∧ (insert y U, V) ∈ S}

@[simp, grind =]
lemma mem_candY_iff {S : Set (Finset ℕ × Finset ℕ)} {U V : Finset ℕ} {y : ℕ} :
    y ∈ candY S U V ↔ y ∈ posNatSet ∧ y ∉ U ∧ (insert y U, V) ∈ S := by
  rfl

/-- **`BC`-strategy (`IsBCStrategy`)**: a family `S` of pairs `(U, V)` of finite subsets of
`posNatSet` (`ℕ_{≥ 1}`) containing `(∅, ∅)` such that for every `(U, V) ∈ S`,
`∑_{x ∈ X_S(U, V)} w_U(x) = ∞` and `∑_{y ∈ Y_S(U, V)} w_V(y) = ∞`. -/
def IsBCStrategy (p : ℕ → unitInterval) (S : Set (Finset ℕ × Finset ℕ)) : Prop :=
  (∀ q ∈ S, (q.1 : Set ℕ) ⊆ posNatSet ∧ (q.2 : Set ℕ) ⊆ posNatSet) ∧
    (∅, ∅) ∈ S ∧
    ∀ U V : Finset ℕ, (U, V) ∈ S →
      weightSum p U (candX S U V) = ∞ ∧ weightSum p V (candY S U V) = ∞

lemma isBCStrategy_def (p : ℕ → unitInterval) (S : Set (Finset ℕ × Finset ℕ)) :
    IsBCStrategy p S =
      ((∀ q ∈ S, (q.1 : Set ℕ) ⊆ posNatSet ∧ (q.2 : Set ℕ) ⊆ posNatSet) ∧
        (∅, ∅) ∈ S ∧
        ∀ U V : Finset ℕ, (U, V) ∈ S →
          weightSum p U (candX S U V) = ∞ ∧ weightSum p V (candY S U V) = ∞) := by
  rfl

/-- Modified weight `w*_U(x)`: equals `w_U(x)` for `⊕`-strategies (`plus = false`) and
`p_{2x} w_U(x)` for `+`-strategies (`plus = true`). -/
noncomputable def weightStar (p : ℕ → unitInterval) (plus : Bool) (U : Finset ℕ) (x : ℕ) : ℝ≥0∞ :=
  if plus then probNat p (2 * x) * weightPos p U x else weightPos p U x

lemma weightStar_def (p : ℕ → unitInterval) (plus : Bool) (U : Finset ℕ) (x : ℕ) :
    weightStar p plus U x =
      if plus then probNat p (2 * x) * weightPos p U x else weightPos p U x := by
  rfl

@[simp]
lemma weightStar_false (p : ℕ → unitInterval) (U : Finset ℕ) (x : ℕ) :
    weightStar p false U x = weightPos p U x := by
  simp [weightStar]

@[simp]
lemma weightStar_true (p : ℕ → unitInterval) (U : Finset ℕ) (x : ℕ) :
    weightStar p true U x = probNat p (2 * x) * weightPos p U x := by
  simp [weightStar]

/-- Candidate extensions `X_S(U) = {x ∈ ℕ_{≥ 1} \ U : U ∪ {x} ∈ S}` for single-set strategies. -/
def candSingle (S : Set (Finset ℕ)) (U : Finset ℕ) : Set ℕ :=
  {x : ℕ | x ∈ posNatSet ∧ x ∉ U ∧ insert x U ∈ S}

@[simp, grind =]
lemma mem_candSingle_iff {S : Set (Finset ℕ)} {U : Finset ℕ} {x : ℕ} :
    x ∈ candSingle S U ↔ x ∈ posNatSet ∧ x ∉ U ∧ insert x U ∈ S := by
  rfl

/-- Common predicate for `⊕`-strategies (`plus = false`) and `+`-strategies (`plus = true`):
a family `S` of finite subsets of `posNatSet` with `∅ ∈ S` such that
`∑_{x ∈ X_S(U)} w*_U(x) = ∞` for every `U ∈ S`. -/
def IsSingleStrategy (p : ℕ → unitInterval) (plus : Bool) (S : Set (Finset ℕ)) : Prop :=
  (∀ U ∈ S, (U : Set ℕ) ⊆ posNatSet) ∧
    ∅ ∈ S ∧
    ∀ U ∈ S, ∑' x : ℕ, (candSingle S U).indicator (weightStar p plus U) x = ∞

lemma isSingleStrategy_def (p : ℕ → unitInterval) (plus : Bool) (S : Set (Finset ℕ)) :
    IsSingleStrategy p plus S =
      ((∀ U ∈ S, (U : Set ℕ) ⊆ posNatSet) ∧
        ∅ ∈ S ∧
        ∀ U ∈ S, ∑' x : ℕ, (candSingle S U).indicator (weightStar p plus U) x = ∞) := by
  rfl

/-- **`⊕`-strategy (`IsOplusStrategy`)** for `B ⊕ B`. -/
def IsOplusStrategy (p : ℕ → unitInterval) (S : Set (Finset ℕ)) : Prop :=
  IsSingleStrategy p false S

lemma isOplusStrategy_def (p : ℕ → unitInterval) (S : Set (Finset ℕ)) :
    IsOplusStrategy p S = IsSingleStrategy p false S := by
  rfl

/-- **`+`-strategy (`IsPlusStrategy`)** for `B + B`. -/
def IsPlusStrategy (p : ℕ → unitInterval) (S : Set (Finset ℕ)) : Prop :=
  IsSingleStrategy p true S

lemma isPlusStrategy_def (p : ℕ → unitInterval) (S : Set (Finset ℕ)) :
    IsPlusStrategy p S = IsSingleStrategy p true S := by
  rfl

/-- Monotonicity of `IsBCStrategy` with respect to pointwise coordinate domination `p ≤ p'`. -/
theorem IsBCStrategy.mono {p p' : ℕ → unitInterval} (hle : ∀ n : ℕ, p n ≤ p' n)
    {S : Set (Finset ℕ × Finset ℕ)} (hS : IsBCStrategy p S) : IsBCStrategy p' S := by
  have hw : ∀ (U : Finset ℕ) (x : ℕ), weightPos p U x ≤ weightPos p' U x := by
    intro U x
    rw [weightPos_def, weightPos_def]
    refine Finset.prod_le_prod fun u _ ↦ ?_
    rw [probNat_def, probNat_def]
    split_ifs
    · exact ENNReal.coe_le_coe.mpr (by rw [← NNReal.coe_le_coe]; exact hle (x + u))
    · exact le_rfl
  refine ⟨hS.1, hS.2.1, fun U V hUV ↦ ⟨?_, ?_⟩⟩
  · refine top_le_iff.mp ?_
    rw [← (hS.2.2 U V hUV).1, weightSum_def, weightSum_def]
    exact Summable.tsum_le_tsum
      (fun x ↦ Set.indicator_le_indicator (hw U x))
      CompleteLattice.summable CompleteLattice.summable
  · refine top_le_iff.mp ?_
    rw [← (hS.2.2 U V hUV).2, weightSum_def, weightSum_def]
    exact Summable.tsum_le_tsum
      (fun x ↦ Set.indicator_le_indicator (hw V x))
      CompleteLattice.summable CompleteLattice.summable

end StrategyDefs

/-! ### 2. Bounded-Overlap Cylinders and Exact Proof of `thm_strategy` and `thm_strategy2` -/

section StrategyTheorems

/-- Unified predicate for `HasPosOplus` (`plus = false`) and `HasPosPlus` (`plus = true`). -/
private def HasPosSingle (plus : Bool) (A : Set ℕ) : Prop :=
  ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧ Set.restrictedAdd B B ⊆ A ∧
    (plus = true → ∀ b ∈ B, 2 * b ∈ A)

private lemma hasPosSingle_false (A : Set ℕ) : HasPosSingle false A ↔ HasPosOplus A := by
  simp [HasPosSingle, hasPosOplus_def]

private lemma self_add_subset_iff (B A : Set ℕ) :
    B + B ⊆ A ↔ Set.restrictedAdd B B ⊆ A ∧ ∀ b ∈ B, 2 * b ∈ A := by
  constructor
  · intro h
    refine ⟨fun _ ⟨b, hb, b', hb', _, heq⟩ ↦ heq ▸ h ⟨b, hb, b', hb', rfl⟩,
      fun b hb ↦ ?_⟩
    rw [two_mul]
    exact h ⟨b, hb, b, hb, rfl⟩
  · rintro ⟨h1, h2⟩ _ ⟨b, hb, b', hb', rfl⟩
    by_cases hbb : b = b'
    · subst hbb
      change b + b ∈ A
      rw [← two_mul]
      exact h2 b hb
    · exact h1 ⟨b, hb, b', hb', hbb, rfl⟩

private lemma hasPosSingle_true (A : Set ℕ) : HasPosSingle true A ↔ HasPosPlus A := by
  simp only [HasPosSingle, hasPosPlus_def, self_add_subset_iff, forall_const]

/-- Translated finset `K_x = x + U` (`plus = false`) or `{2x} ∪ (x + U)` (`plus = true`). -/
private def cylSetStar (plus : Bool) (U : Finset ℕ) (x : ℕ) : Finset ℕ :=
  if plus then insert (2 * x) (U.image (x + ·)) else U.image (x + ·)

private lemma mem_cylNat_shift {ω : ℕ → Bool} {U : Finset ℕ} {x : ℕ} :
    ω ∈ cylNat (U.image (x + ·)) ↔ ∀ u ∈ U, x + u ∈ randPosSet ω := by
  rw [mem_cylNat_iff]
  exact ⟨fun h u hu ↦ h (x + u) (Finset.mem_image_of_mem _ hu),
    fun h z hz ↦ by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz; exact h u hu⟩

private lemma mem_cylNat_cylSetStar {ω : ℕ → Bool} {plus : Bool} {U : Finset ℕ} {x : ℕ} :
    ω ∈ cylNat (cylSetStar plus U x) ↔
      (∀ u ∈ U, x + u ∈ randPosSet ω) ∧ (plus = true → 2 * x ∈ randPosSet ω) := by
  cases plus
  · simp only [cylSetStar, Bool.false_eq_true, ↓reduceIte, false_implies, and_true]
    exact mem_cylNat_shift
  · simp only [cylSetStar, ↓reduceIte, mem_cylNat_iff, Finset.mem_insert, forall_eq_or_imp,
      Finset.mem_image, forall_const]
    exact ⟨fun ⟨h2, hU⟩ ↦ ⟨fun u hu ↦ hU _ ⟨u, hu, rfl⟩, h2⟩,
      fun ⟨hU, h2⟩ ↦ ⟨h2, fun z hz ↦ by obtain ⟨u, hu, rfl⟩ := hz; exact hU u hu⟩⟩

private lemma measure_cylNat_cylSetStar (p : ℕ → unitInterval) (plus : Bool) (U : Finset ℕ)
    {x : ℕ} (hx : plus = true → x ∉ U) :
    bernoulliProdMeasure p (cylNat (cylSetStar plus U x)) = weightStar p plus U x := by
  cases plus
  · simp [cylSetStar, weightStar, measure_cylNat_shift]
  · have hnot : 2 * x ∉ U.image (x + ·) := by
      intro hmem
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
      have hux : u = x := by omega
      exact hx rfl (hux ▸ hu)
    simp only [cylSetStar, ↓reduceIte, weightStar_true]
    rw [measure_cylNat, Finset.prod_insert hnot, ← measure_cylNat, measure_cylNat_shift]

private lemma cylSetStar_overlap_bound (plus : Bool) (U : Finset ℕ) (x : ℕ) :
    ∃ T : Finset ℕ, T.card ≤ U.card ^ 2 + 2 * U.card ∧
      ∀ x' : ℕ, x' ≠ x → ¬ Disjoint (cylSetStar plus U x) (cylSetStar plus U x') → x' ∈ T := by
  refine ⟨((U ×ˢ U).image fun q ↦ x + q.1 - q.2) ∪ (U.image fun u ↦ (x + u) / 2) ∪
    (U.image fun u ↦ 2 * x - u), ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    refine (add_le_add (Finset.card_union_le _ _) Finset.card_image_le).trans ?_
    have h1 := (Finset.card_image_le (s := U ×ˢ U) (f := fun q ↦ x + q.1 - q.2)).trans
      (Finset.card_product U U).le
    rw [sq]
    have h2 := Finset.card_image_le (s := U) (f := fun u ↦ (x + u) / 2)
    omega
  · intro x' hne hndisj
    rw [Finset.not_disjoint_iff] at hndisj
    obtain ⟨z, hz, hz'⟩ := hndisj
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product]
    cases plus
    · simp only [cylSetStar, Bool.false_eq_true, ↓reduceIte, Finset.mem_image] at hz hz'
      obtain ⟨u, hu, rfl⟩ := hz
      obtain ⟨u', hu', heq⟩ := hz'
      exact Or.inl (Or.inl ⟨(u, u'), ⟨hu, hu'⟩, by simp; omega⟩)
    · simp only [cylSetStar, ↓reduceIte, Finset.mem_insert, Finset.mem_image] at hz hz'
      rcases hz with rfl | ⟨u, hu, rfl⟩ <;> rcases hz' with heq | ⟨u', hu', heq⟩
      · exact absurd (by omega) hne
      · exact Or.inr ⟨u', hu', by omega⟩
      · exact Or.inl (Or.inr ⟨u, hu, by omega⟩)
      · exact Or.inl (Or.inl ⟨(u, u'), ⟨hu, hu'⟩, by simp; omega⟩)

private lemma overlap_bound_subtype {K : ℕ → Finset ℕ} {M : ℕ}
    (h : ∀ x : ℕ, ∃ T : Finset ℕ, T.card ≤ M ∧
      ∀ x' : ℕ, x' ≠ x → ¬ Disjoint (K x) (K x') → x' ∈ T)
    (s : Set ℕ) :
    ∀ x : s, ∃ T : Finset s, T.card ≤ M ∧
      ∀ x' : s, x' ≠ x → ¬ Disjoint (K x) (K x') → x' ∈ T := by
  classical
  intro x
  obtain ⟨T, hTc, hT⟩ := h x
  refine ⟨T.subtype (· ∈ s), (Finset.card_subtype _ _).le.trans
    ((Finset.card_filter_le _ _).trans hTc), fun x' hne hK ↦ ?_⟩
  rw [Finset.mem_subtype]
  exact hT x' (fun e ↦ hne (Subtype.ext e)) hK

private lemma ae_infinite_cylSetStar (p : ℕ → unitInterval) (plus : Bool) (U : Finset ℕ)
    (X : Set ℕ) (hXU : plus = true → ∀ x ∈ X, x ∉ U)
    (hsum : ∑' x : ℕ, X.indicator (weightStar p plus U) x = ∞) :
    ∀ᵐ ω ∂bernoulliProdMeasure p, {x : ℕ | x ∈ X ∧ ω ∈ cylNat (cylSetStar plus U x)}.Infinite := by
  have hb := overlap_bound_subtype (fun x ↦ cylSetStar_overlap_bound plus U x) X
  have hsum' : ∑' x : X, bernoulliProdMeasure p (cylNat (cylSetStar plus U x)) = ∞ := by
    rw [← hsum, ← _root_.tsum_subtype]
    exact tsum_congr fun x ↦ measure_cylNat_cylSetStar p plus U fun hp ↦ hXU hp x x.2
  filter_upwards [lem_BC_nat p (fun x : X ↦ cylSetStar plus U x) _ hb hsum'] with ω hω
  refine (hω.image Subtype.val_injective.injOn).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x.2, hx⟩

private lemma iUnion_infinite_of_card_ge {F : ℕ → Finset ℕ} (h : ∀ r : ℕ, r ≤ (F r).card) :
    (⋃ r : ℕ, (F r : Set ℕ)).Infinite := by
  intro hfin
  have hsub : (F (hfin.toFinset.card + 1) : Set ℕ) ⊆ hfin.toFinset := by
    intro x hx
    rw [Set.Finite.coe_toFinset]
    exact Set.mem_iUnion.mpr ⟨_, hx⟩
  have hle := Finset.card_le_card (Finset.coe_subset.mp hsub)
  have hge := h (hfin.toFinset.card + 1)
  omega

/-- Greedy alternating construction of infinite `B, C ⊆ posNatSet` with `B + C ⊆ A`. -/
private lemma greedy_BC (S : Set (Finset ℕ × Finset ℕ)) (A : Set ℕ)
    (hpos : ∀ q ∈ S, (q.1 : Set ℕ) ⊆ posNatSet ∧ (q.2 : Set ℕ) ⊆ posNatSet)
    (h0 : (∅, ∅) ∈ S)
    (hX : ∀ U V : Finset ℕ, (U, V) ∈ S → ∃ x ∈ candX S U V, ∀ u ∈ U, x + u ∈ A)
    (hY : ∀ U V : Finset ℕ, (U, V) ∈ S → ∃ y ∈ candY S U V, ∀ v ∈ V, y + v ∈ A) :
    HasPosSumset A := by
  classical
  let St := {q : Finset ℕ × Finset ℕ // q ∈ S ∧ ∀ u ∈ q.1, ∀ v ∈ q.2, u + v ∈ A}
  have step : ∀ q : St, ∃ q' : St, q.1.1 ⊆ q'.1.1 ∧ q.1.2 ⊆ q'.1.2 ∧
      q.1.1.card + 1 = q'.1.1.card ∧ q.1.2.card + 1 = q'.1.2.card := by
    rintro ⟨⟨U, V⟩, hS, hA⟩
    obtain ⟨x, ⟨_, hxV, hxS⟩, hxA⟩ := hX U V hS
    obtain ⟨y, ⟨_, hyU, hyS⟩, hyA⟩ := hY U (insert x V) hxS
    refine ⟨⟨(insert y U, insert x V), hyS, ?_⟩, Finset.subset_insert _ _,
      Finset.subset_insert _ _, (Finset.card_insert_of_notMem hyU).symm,
      (Finset.card_insert_of_notMem hxV).symm⟩
    simp only [Finset.mem_insert]
    rintro u (rfl | hu) v hv
    · exact hyA v (Finset.mem_insert.mpr hv)
    · rcases hv with rfl | hv
      · rw [add_comm]; exact hxA u hu
      · exact hA u hu v hv
  choose nx hnx using step
  let q0 : St := ⟨(∅, ∅), h0, by simp⟩
  let seq : ℕ → St := fun r ↦ nx^[r] q0
  have hsucc : ∀ r : ℕ, seq (r + 1) = nx (seq r) := fun r ↦ Function.iterate_succ_apply' _ _ _
  have hmono1 : Monotone fun r ↦ (seq r).1.1 :=
    monotone_nat_of_le_succ fun r ↦ by rw [hsucc]; exact (hnx _).1
  have hmono2 : Monotone fun r ↦ (seq r).1.2 :=
    monotone_nat_of_le_succ fun r ↦ by rw [hsucc]; exact (hnx _).2.1
  have hcard : ∀ r : ℕ, (seq r).1.1.card = r ∧ (seq r).1.2.card = r := by
    intro r
    induction r with
    | zero => simp [seq, q0]
    | succ r ih => rw [hsucc]; exact ⟨by rw [← (hnx _).2.2.1, ih.1], by rw [← (hnx _).2.2.2, ih.2]⟩
  rw [hasPosSumset_def]
  refine ⟨⋃ r : ℕ, ((seq r).1.1 : Set ℕ), ⋃ r : ℕ, ((seq r).1.2 : Set ℕ),
    Set.iUnion_subset (fun r ↦ (hpos _ (seq r).2.1).1),
    Set.iUnion_subset (fun r ↦ (hpos _ (seq r).2.1).2),
    iUnion_infinite_of_card_ge (fun r ↦ (hcard r).1.ge),
    iUnion_infinite_of_card_ge (fun r ↦ (hcard r).2.ge), ?_⟩
  rintro _ ⟨b, hb, c, hc, rfl⟩
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hb
  obtain ⟨r', hr'⟩ := Set.mem_iUnion.mp hc
  exact (seq (max r r')).2.2 b (hmono1 (le_max_left r r') hr) c (hmono2 (le_max_right r r') hr')

/-- Sufficiency half of `thm_strategy`: if `p` admits a `BC`-strategy, then almost surely
`HasPosSumset (randPosSet ω)` holds. -/
theorem ae_hasPosSumset_of_isBCStrategy {p : ℕ → unitInterval}
    {S : Set (Finset ℕ × Finset ℕ)} (hS : IsBCStrategy p S) :
    ∀ᵐ ω ∂bernoulliProdMeasure p, HasPosSumset (randPosSet ω) := by
  have hX : ∀ q : Finset ℕ × Finset ℕ, ∀ᵐ ω ∂bernoulliProdMeasure p, q ∈ S →
      {x : ℕ | x ∈ candX S q.1 q.2 ∧ ω ∈ cylNat (cylSetStar false q.1 x)}.Infinite := by
    intro q
    by_cases hq : q ∈ S
    · have hdiv : ∑' x : ℕ, (candX S q.1 q.2).indicator (weightStar p false q.1) x = ∞ := by
        have hfun : weightStar p false q.1 = weightPos p q.1 := funext (weightStar_false p q.1)
        rw [hfun, ← weightSum_def]
        exact (hS.2.2 q.1 q.2 hq).1
      exact (ae_infinite_cylSetStar p false q.1 _ (fun h ↦ Bool.noConfusion h) hdiv).mono
        fun _ h _ ↦ h
    · exact ae_of_all _ fun _ h ↦ absurd h hq
  have hY : ∀ q : Finset ℕ × Finset ℕ, ∀ᵐ ω ∂bernoulliProdMeasure p, q ∈ S →
      {y : ℕ | y ∈ candY S q.1 q.2 ∧ ω ∈ cylNat (cylSetStar false q.2 y)}.Infinite := by
    intro q
    by_cases hq : q ∈ S
    · have hdiv : ∑' y : ℕ, (candY S q.1 q.2).indicator (weightStar p false q.2) y = ∞ := by
        have hfun : weightStar p false q.2 = weightPos p q.2 := funext (weightStar_false p q.2)
        rw [hfun, ← weightSum_def]
        exact (hS.2.2 q.1 q.2 hq).2
      exact (ae_infinite_cylSetStar p false q.2 _ (fun h ↦ Bool.noConfusion h) hdiv).mono
        fun _ h _ ↦ h
    · exact ae_of_all _ fun _ h ↦ absurd h hq
  filter_upwards [ae_all_iff.mpr hX, ae_all_iff.mpr hY] with ω h1 h2
  refine greedy_BC S (randPosSet ω) hS.1 hS.2.1 (fun U V hUV ↦ ?_) (fun U V hUV ↦ ?_)
  · obtain ⟨x, hx, hc⟩ := (h1 (U, V) hUV).nonempty
    exact ⟨x, hx, (mem_cylNat_cylSetStar.mp hc).1⟩
  · obtain ⟨y, hy, hc⟩ := (h2 (U, V) hUV).nonempty
    exact ⟨y, hy, (mem_cylNat_cylSetStar.mp hc).1⟩

/-- Auxiliary extension predicate `E(U, V)` for finite `U, V ⊆ posNatSet`: there exist infinite
`B', C' ⊆ posNatSet` with `U + C' ⊆ A`, `B' + V ⊆ A`, and `B' + C' ⊆ A`. -/
private def ExtEventBC (U V : Finset ℕ) (A : Set ℕ) : Prop :=
  ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
    (∀ u ∈ U, ∀ c ∈ C, u + c ∈ A) ∧ (∀ b ∈ B, ∀ v ∈ V, b + v ∈ A) ∧ B + C ⊆ A

private lemma ExtEventBC.swap {U V : Finset ℕ} {A : Set ℕ} (h : ExtEventBC U V A) :
    ExtEventBC V U A := by
  obtain ⟨B, C, hBp, hCp, hB, hC, h1, h2, h3⟩ := h
  refine ⟨C, B, hCp, hBp, hC, hB, fun v hv b hb ↦ ?_, fun c hc u hu ↦ ?_, ?_⟩
  · rw [add_comm]; exact h2 b hb v hv
  · rw [add_comm]; exact h1 u hu c hc
  · rintro _ ⟨c, hc, b, hb, rfl⟩
    change c + b ∈ A
    rw [add_comm]
    exact h3 ⟨b, hb, c, hc, rfl⟩

private lemma extEventBC_empty (A : Set ℕ) : ExtEventBC ∅ ∅ A ↔ HasPosSumset A := by
  simp [ExtEventBC, hasPosSumset_def]

private lemma ExtEventBC.insert_right {U V : Finset ℕ} {A B C : Set ℕ}
    (hBp : B ⊆ posNatSet) (hCp : C ⊆ posNatSet) (hB : B.Infinite) (hC : C.Infinite)
    (h1 : ∀ u ∈ U, ∀ c ∈ C, u + c ∈ A) (h2 : ∀ b ∈ B, ∀ v ∈ V, b + v ∈ A)
    (h3 : B + C ⊆ A) {x : ℕ} (hx : x ∈ C) :
    ExtEventBC U (insert x V) A := by
  refine ⟨B, C \ {x}, hBp, fun z hz ↦ hCp hz.1, hB, hC.sdiff (Set.finite_singleton x),
    fun u hu c hc ↦ h1 u hu c hc.1, fun b hb v hv ↦ ?_,
    fun _ ⟨b, hb, c, hc, heq⟩ ↦ h3 ⟨b, hb, c, hc.1, heq⟩⟩
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact h3 ⟨b, hb, v, hx, rfl⟩
  · exact h2 b hb v hv

private def optimalBCStrategy (p : ℕ → unitInterval) : Set (Finset ℕ × Finset ℕ) :=
  {q | (q.1 : Set ℕ) ⊆ posNatSet ∧ (q.2 : Set ℕ) ⊆ posNatSet ∧
    bernoulliProdMeasure p {ω : ℕ → Bool | ExtEventBC q.1 q.2 (randPosSet ω)} ≠ 0}

private lemma mem_optimalBCStrategy_swap {p : ℕ → unitInterval} {U V : Finset ℕ} :
    (U, V) ∈ optimalBCStrategy p ↔ (V, U) ∈ optimalBCStrategy p := by
  have heq : {ω : ℕ → Bool | ExtEventBC U V (randPosSet ω)} =
      {ω : ℕ → Bool | ExtEventBC V U (randPosSet ω)} :=
    Set.ext fun _ ↦ ⟨ExtEventBC.swap, ExtEventBC.swap⟩
  simp only [optimalBCStrategy, Set.mem_ofPred_eq, heq]
  tauto

private lemma candY_optimalBCStrategy (p : ℕ → unitInterval) (U V : Finset ℕ) :
    candY (optimalBCStrategy p) U V = candX (optimalBCStrategy p) V U := by
  ext y
  simp only [mem_candY_iff, mem_candX_iff, mem_optimalBCStrategy_swap (U := insert y U)]

private lemma optimalBCStrategy_cond_a (p : ℕ → unitInterval) {U V : Finset ℕ}
    (hq : (U, V) ∈ optimalBCStrategy p) :
    weightSum p U (candX (optimalBCStrategy p) U V) = ∞ := by
  classical
  by_contra hfin
  apply hq.2.2
  set X := candX (optimalBCStrategy p) U V
  let s : ℕ → Set (ℕ → Bool) := fun x ↦ if x ∈ X then cylNat (U.image (x + ·)) else ∅
  have hs : ∑' x : ℕ, bernoulliProdMeasure p (s x) ≠ ∞ := by
    have heq : ∀ x : ℕ, bernoulliProdMeasure p (s x) = X.indicator (weightPos p U) x := by
      intro x
      by_cases hx : x ∈ X <;> simp [s, hx, measure_cylNat_shift]
    simpa only [heq, ← weightSum_def] using hfin
  have h1 : ∀ᵐ ω ∂bernoulliProdMeasure p,
      ∀ x : ℕ, x ∈ posNatSet → x ∉ V → (U, insert x V) ∉ optimalBCStrategy p →
        ¬ ExtEventBC U (insert x V) (randPosSet ω) := by
    rw [ae_all_iff]
    intro x
    by_cases hx : x ∈ posNatSet ∧ x ∉ V ∧ (U, insert x V) ∉ optimalBCStrategy p
    · have hV' : (↑(insert x V) : Set ℕ) ⊆ posNatSet := by
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hx.1, hq.2.1⟩
      have h0 : bernoulliProdMeasure p {ω | ExtEventBC U (insert x V) (randPosSet ω)} = 0 := by
        by_contra hnz
        exact hx.2.2 ⟨hq.1, hV', hnz⟩
      exact (measure_eq_zero_iff_ae_notMem.mp h0).mono fun _ h _ _ _ ↦ h
    · exact ae_of_all _ fun _ hp hv hn ↦ absurd ⟨hp, hv, hn⟩ hx
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [h1, ae_finite_setOfPred_mem hs] with ω hω hfin' hE
  obtain ⟨B, C, hBp, hCp, hB, hC, hU, hV, hBC⟩ := hE
  refine ((hC.sdiff V.finite_toSet).mono fun x hx ↦ ?_) hfin'
  have hxpos : x ∈ posNatSet := hCp hx.1
  have hxX : x ∈ X := by
    refine ⟨hxpos, hx.2, ?_⟩
    by_contra hn
    exact hω x hxpos hx.2 hn (ExtEventBC.insert_right hBp hCp hB hC hU hV hBC hx.1)
  change ω ∈ s x
  simp only [s, hxX, ↓reduceIte, mem_cylNat_shift]
  intro u hu
  rw [add_comm]
  exact hU u hu x hx.1

private lemma isBCStrategy_optimalBCStrategy (p : ℕ → unitInterval)
    (h : bernoulliProdMeasure p eventBC ≠ 0) :
    IsBCStrategy p (optimalBCStrategy p) := by
  refine ⟨fun _ hq ↦ ⟨hq.1, hq.2.1⟩, ?_, fun U V hq ↦ ⟨optimalBCStrategy_cond_a p hq, ?_⟩⟩
  · refine ⟨by simp, by simp, ?_⟩
    have hev : {ω : ℕ → Bool | ExtEventBC ∅ ∅ (randPosSet ω)} = eventBC := by
      ext ω
      simp [extEventBC_empty]
    rwa [hev]
  · rw [candY_optimalBCStrategy]
    exact optimalBCStrategy_cond_a p (mem_optimalBCStrategy_swap.mp hq)

/-- Almost-sure form of `thm_strategy`: `HasPosSumset (randPosSet ω)` satisfies a `0`–`1` dichotomy
and holds almost surely iff `p` admits a `BC`-strategy. -/
theorem thm_strategy_ae (p : ℕ → unitInterval) :
    ((∀ᵐ ω ∂bernoulliProdMeasure p, HasPosSumset (randPosSet ω)) ∨
        (∀ᵐ ω ∂bernoulliProdMeasure p, ¬ HasPosSumset (randPosSet ω))) ∧
      ((∀ᵐ ω ∂bernoulliProdMeasure p, HasPosSumset (randPosSet ω)) ↔
        ∃ S, IsBCStrategy p S) := by
  have key : (∃ S, IsBCStrategy p S) ∨
      ∀ᵐ ω ∂bernoulliProdMeasure p, ¬ HasPosSumset (randPosSet ω) := by
    by_cases h : bernoulliProdMeasure p eventBC = 0
    · exact Or.inr ((measure_eq_zero_iff_ae_notMem.mp h).mono fun _ hω ↦ by
        rwa [mem_eventBC_iff] at hω)
    · exact Or.inl ⟨optimalBCStrategy p, isBCStrategy_optimalBCStrategy p h⟩
  refine ⟨key.imp (fun ⟨_, hS⟩ ↦ ae_hasPosSumset_of_isBCStrategy hS) id,
    ⟨fun h ↦ key.resolve_right fun h' ↦ ?_,
      fun ⟨_, hS⟩ ↦ ae_hasPosSumset_of_isBCStrategy hS⟩⟩
  obtain ⟨ω, h1, h2⟩ := (h.and h').exists
  exact h2 h1

/-- **`BC`-strategy theorem (`thm_strategy`)**: `P_p(E_{BC}) ∈ {0, 1}`, and `P_p(E_{BC}) = 1` if
and only if `p` admits a `BC`-strategy. -/
theorem thm_strategy (p : ℕ → unitInterval) :
    bernoulliProdMeasure p eventBC ∈ ({0, 1} : Set ℝ≥0∞) ∧
      (bernoulliProdMeasure p eventBC = 1 ↔ ∃ S, IsBCStrategy p S) := by
  have hm := nullMeasurableSet_eventBC p
  obtain ⟨hdich, hiff⟩ := thm_strategy_ae p
  have hdich' : (∀ᵐ ω ∂bernoulliProdMeasure p, ω ∉ eventBC) ∨
      (∀ᵐ ω ∂bernoulliProdMeasure p, ω ∈ eventBC) :=
    hdich.symm.imp (fun h ↦ h.mono fun _ ↦ by simp) (fun h ↦ h.mono fun _ ↦ by simp)
  refine ⟨hdich'.imp prob_eq_zero_iff_ae.mpr (prob_eq_one_iff_ae hm).mpr, ?_⟩
  rw [prob_eq_one_iff_ae hm, ← hiff]
  exact Filter.eventually_congr (ae_of_all _ fun _ ↦ mem_eventBC_iff)

/-- Greedy single-set construction of an infinite `B ⊆ posNatSet` witnessing
`HasPosSingle plus A`. -/
private lemma greedy_single (plus : Bool) (S : Set (Finset ℕ)) (A : Set ℕ)
    (hpos : ∀ U ∈ S, (U : Set ℕ) ⊆ posNatSet) (h0 : ∅ ∈ S)
    (hX : ∀ U ∈ S, ∃ x ∈ candSingle S U, (∀ u ∈ U, x + u ∈ A) ∧ (plus = true → 2 * x ∈ A)) :
    HasPosSingle plus A := by
  classical
  let St := {U : Finset ℕ // U ∈ S ∧ (∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → u + u' ∈ A) ∧
    (plus = true → ∀ u ∈ U, 2 * u ∈ A)}
  have step : ∀ U : St, ∃ U' : St, U.1 ⊆ U'.1 ∧ U.1.card + 1 = U'.1.card := by
    rintro ⟨U, hS, hA, h2⟩
    obtain ⟨x, ⟨_, hxU, hxS⟩, hxA, hx2⟩ := hX U hS
    refine ⟨⟨insert x U, hxS, ?_, ?_⟩, Finset.subset_insert _ _,
      (Finset.card_insert_of_notMem hxU).symm⟩
    · simp only [Finset.mem_insert]
      rintro u (rfl | hu) u' (rfl | hu') hne
      · exact absurd rfl hne
      · exact hxA u' hu'
      · rw [add_comm]; exact hxA u hu
      · exact hA u hu u' hu' hne
    · intro hp u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hx2 hp
      · exact h2 hp u hu
  choose nx hnx using step
  let q0 : St := ⟨∅, h0, by simp, by simp⟩
  let seq : ℕ → St := fun r ↦ nx^[r] q0
  have hsucc : ∀ r : ℕ, seq (r + 1) = nx (seq r) := fun r ↦ Function.iterate_succ_apply' _ _ _
  have hmono : Monotone fun r ↦ (seq r).1 :=
    monotone_nat_of_le_succ fun r ↦ by rw [hsucc]; exact (hnx _).1
  have hcard : ∀ r : ℕ, (seq r).1.card = r := by
    intro r
    induction r with
    | zero => simp [seq, q0]
    | succ r ih => rw [hsucc, ← (hnx _).2, ih]
  refine ⟨⋃ r : ℕ, ((seq r).1 : Set ℕ), Set.iUnion_subset (fun r ↦ hpos _ (seq r).2.1),
    iUnion_infinite_of_card_ge (fun r ↦ (hcard r).ge), ?_, ?_⟩
  · rintro _ ⟨b, hb, b', hb', hne, rfl⟩
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hb
    obtain ⟨r', hr'⟩ := Set.mem_iUnion.mp hb'
    exact (seq (max r r')).2.2.1 b (hmono (le_max_left r r') hr) b'
      (hmono (le_max_right r r') hr') hne
  · intro hp b hb
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hb
    exact (seq r).2.2.2 hp b hr

private lemma ae_hasPosSingle_of_isSingleStrategy {p : ℕ → unitInterval} {plus : Bool}
    {S : Set (Finset ℕ)} (hS : IsSingleStrategy p plus S) :
    ∀ᵐ ω ∂bernoulliProdMeasure p, HasPosSingle plus (randPosSet ω) := by
  have hX : ∀ U : Finset ℕ, ∀ᵐ ω ∂bernoulliProdMeasure p, U ∈ S →
      {x : ℕ | x ∈ candSingle S U ∧ ω ∈ cylNat (cylSetStar plus U x)}.Infinite := by
    intro U
    by_cases hU : U ∈ S
    · exact (ae_infinite_cylSetStar p plus U _
        (fun _ (x : ℕ) hx ↦ (mem_candSingle_iff.mp hx).2.1) (hS.2.2 U hU)).mono
        fun _ h _ ↦ h
    · exact ae_of_all _ fun _ h ↦ absurd h hU
  filter_upwards [ae_all_iff.mpr hX] with ω h1
  refine greedy_single plus S (randPosSet ω) hS.1 hS.2.1 fun U hU ↦ ?_
  obtain ⟨x, hx, hc⟩ := (h1 U hU).nonempty
  exact ⟨x, hx, mem_cylNat_cylSetStar.mp hc⟩

private def ExtEventSingle (plus : Bool) (U : Finset ℕ) (A : Set ℕ) : Prop :=
  ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧ (∀ u ∈ U, ∀ b ∈ B, u + b ∈ A) ∧
    Set.restrictedAdd B B ⊆ A ∧ (plus = true → ∀ b ∈ B, 2 * b ∈ A)

private lemma extEventSingle_empty (plus : Bool) (A : Set ℕ) :
    ExtEventSingle plus ∅ A ↔ HasPosSingle plus A := by
  simp [ExtEventSingle, HasPosSingle]

private def optimalSingleStrategy (p : ℕ → unitInterval) (plus : Bool) : Set (Finset ℕ) :=
  {U | (U : Set ℕ) ⊆ posNatSet ∧
    bernoulliProdMeasure p {ω : ℕ → Bool | ExtEventSingle plus U (randPosSet ω)} ≠ 0}

private lemma optimalSingleStrategy_cond (p : ℕ → unitInterval) (plus : Bool) {U : Finset ℕ}
    (hU : U ∈ optimalSingleStrategy p plus) :
    ∑' x : ℕ, (candSingle (optimalSingleStrategy p plus) U).indicator
      (weightStar p plus U) x = ∞ := by
  classical
  by_contra hfin
  apply hU.2
  set X := candSingle (optimalSingleStrategy p plus) U
  let s : ℕ → Set (ℕ → Bool) := fun x ↦ if x ∈ X then cylNat (cylSetStar plus U x) else ∅
  have hs : ∑' x : ℕ, bernoulliProdMeasure p (s x) ≠ ∞ := by
    have heq : ∀ x : ℕ, bernoulliProdMeasure p (s x) = X.indicator (weightStar p plus U) x := by
      intro x
      by_cases hx : x ∈ X
      · simp [s, hx, measure_cylNat_cylSetStar p plus U fun _ ↦ hx.2.1]
      · simp [s, hx]
    simpa only [heq] using hfin
  have h1 : ∀ᵐ ω ∂bernoulliProdMeasure p,
      ∀ x : ℕ, x ∈ posNatSet → x ∉ U → insert x U ∉ optimalSingleStrategy p plus →
        ¬ ExtEventSingle plus (insert x U) (randPosSet ω) := by
    rw [ae_all_iff]
    intro x
    by_cases hx : x ∈ posNatSet ∧ x ∉ U ∧ insert x U ∉ optimalSingleStrategy p plus
    · have hU' : (↑(insert x U) : Set ℕ) ⊆ posNatSet := by
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hx.1, hU.1⟩
      have h0 : bernoulliProdMeasure p
          {ω | ExtEventSingle plus (insert x U) (randPosSet ω)} = 0 := by
        by_contra hnz
        exact hx.2.2 ⟨hU', hnz⟩
      exact (measure_eq_zero_iff_ae_notMem.mp h0).mono fun _ h _ _ _ ↦ h
    · exact ae_of_all _ fun _ hp hu hn ↦ absurd ⟨hp, hu, hn⟩ hx
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [h1, ae_finite_setOfPred_mem hs] with ω hω hfin' hE
  obtain ⟨B, hBp, hB, hU', hB2, hpl⟩ := hE
  refine ((hB.sdiff U.finite_toSet).mono fun x hx ↦ ?_) hfin'
  have hxpos : x ∈ posNatSet := hBp hx.1
  have hxX : x ∈ X := by
    refine ⟨hxpos, hx.2, ?_⟩
    by_contra hn
    refine hω x hxpos hx.2 hn ⟨B \ {x}, fun z hz ↦ hBp hz.1,
      hB.sdiff (Set.finite_singleton x), ?_, ?_, ?_⟩
    · intro u hu b hb
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hB2 ⟨u, hx.1, b, hb.1, fun h ↦ hb.2 h.symm, rfl⟩
      · exact hU' u hu b hb.1
    · rintro _ ⟨b, hb, b', hb', hne, rfl⟩
      exact hB2 ⟨b, hb.1, b', hb'.1, hne, rfl⟩
    · exact fun hp b hb ↦ hpl hp b hb.1
  change ω ∈ s x
  simp only [s, hxX, ↓reduceIte, mem_cylNat_cylSetStar]
  exact ⟨fun u hu ↦ by rw [add_comm]; exact hU' u hu x hx.1, fun hp ↦ hpl hp x hx.1⟩

private lemma thm_singleStrategy_ae (p : ℕ → unitInterval) (plus : Bool) :
    ((∀ᵐ ω ∂bernoulliProdMeasure p, HasPosSingle plus (randPosSet ω)) ∨
        (∀ᵐ ω ∂bernoulliProdMeasure p, ¬ HasPosSingle plus (randPosSet ω))) ∧
      ((∀ᵐ ω ∂bernoulliProdMeasure p, HasPosSingle plus (randPosSet ω)) ↔
        ∃ S, IsSingleStrategy p plus S) := by
  have key : (∃ S, IsSingleStrategy p plus S) ∨
      ∀ᵐ ω ∂bernoulliProdMeasure p, ¬ HasPosSingle plus (randPosSet ω) := by
    by_cases h : bernoulliProdMeasure p {ω | HasPosSingle plus (randPosSet ω)} = 0
    · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp h)
    · refine Or.inl ⟨optimalSingleStrategy p plus, fun _ hU ↦ hU.1,
        ⟨by simp, by simpa [extEventSingle_empty] using h⟩,
        fun _ hU ↦ optimalSingleStrategy_cond p plus hU⟩
  refine ⟨key.imp (fun ⟨_, hS⟩ ↦ ae_hasPosSingle_of_isSingleStrategy hS) id,
    ⟨fun h ↦ key.resolve_right fun h' ↦ ?_,
      fun ⟨_, hS⟩ ↦ ae_hasPosSingle_of_isSingleStrategy hS⟩⟩
  obtain ⟨ω, h1, h2⟩ := (h.and h').exists
  exact h2 h1

/-- Almost-sure form of `thm_strategy2` for `B ⊕ B`. -/
theorem thm_strategy2_oplus_ae (p : ℕ → unitInterval) :
    ((∀ᵐ ω ∂bernoulliProdMeasure p, HasPosOplus (randPosSet ω)) ∨
        (∀ᵐ ω ∂bernoulliProdMeasure p, ¬ HasPosOplus (randPosSet ω))) ∧
      ((∀ᵐ ω ∂bernoulliProdMeasure p, HasPosOplus (randPosSet ω)) ↔
        ∃ S, IsOplusStrategy p S) := by
  simpa only [hasPosSingle_false, isOplusStrategy_def] using thm_singleStrategy_ae p false

/-- Almost-sure form of `thm_strategy2` for `B + B`. -/
theorem thm_strategy2_plus_ae (p : ℕ → unitInterval) :
    ((∀ᵐ ω ∂bernoulliProdMeasure p, HasPosPlus (randPosSet ω)) ∨
        (∀ᵐ ω ∂bernoulliProdMeasure p, ¬ HasPosPlus (randPosSet ω))) ∧
      ((∀ᵐ ω ∂bernoulliProdMeasure p, HasPosPlus (randPosSet ω)) ↔
        ∃ S, IsPlusStrategy p S) := by
  simpa only [hasPosSingle_true, isPlusStrategy_def] using thm_singleStrategy_ae p true

/-- **`⊕`-strategy theorem (`thm_strategy2`, `B ⊕ B` part)**: `P_p(E_⊕) ∈ {0, 1}`, and
`P_p(E_⊕) = 1` if and only if `p` admits an `⊕`-strategy. -/
theorem thm_strategy2_oplus (p : ℕ → unitInterval) :
    bernoulliProdMeasure p eventOplus ∈ ({0, 1} : Set ℝ≥0∞) ∧
      (bernoulliProdMeasure p eventOplus = 1 ↔ ∃ S, IsOplusStrategy p S) := by
  have hm := nullMeasurableSet_eventOplus p
  obtain ⟨hdich, hiff⟩ := thm_strategy2_oplus_ae p
  have hdich' : (∀ᵐ ω ∂bernoulliProdMeasure p, ω ∉ eventOplus) ∨
      (∀ᵐ ω ∂bernoulliProdMeasure p, ω ∈ eventOplus) :=
    hdich.symm.imp (fun h ↦ h.mono fun _ ↦ by simp) (fun h ↦ h.mono fun _ ↦ by simp)
  refine ⟨hdich'.imp prob_eq_zero_iff_ae.mpr (prob_eq_one_iff_ae hm).mpr, ?_⟩
  rw [prob_eq_one_iff_ae hm, ← hiff]
  exact Filter.eventually_congr (ae_of_all _ fun _ ↦ mem_eventOplus_iff)

/-- **`+`-strategy theorem (`thm_strategy2`, `B + B` part)**: `P_p(E_+) ∈ {0, 1}`, and
`P_p(E_+) = 1` if and only if `p` admits a `+`-strategy. -/
theorem thm_strategy2_plus (p : ℕ → unitInterval) :
    bernoulliProdMeasure p eventPlus ∈ ({0, 1} : Set ℝ≥0∞) ∧
      (bernoulliProdMeasure p eventPlus = 1 ↔ ∃ S, IsPlusStrategy p S) := by
  have hm := nullMeasurableSet_eventPlus p
  obtain ⟨hdich, hiff⟩ := thm_strategy2_plus_ae p
  have hdich' : (∀ᵐ ω ∂bernoulliProdMeasure p, ω ∉ eventPlus) ∨
      (∀ᵐ ω ∂bernoulliProdMeasure p, ω ∈ eventPlus) :=
    hdich.symm.imp (fun h ↦ h.mono fun _ ↦ by simp) (fun h ↦ h.mono fun _ ↦ by simp)
  refine ⟨hdich'.imp prob_eq_zero_iff_ae.mpr (prob_eq_one_iff_ae hm).mpr, ?_⟩
  rw [prob_eq_one_iff_ae hm, ← hiff]
  exact Filter.eventually_congr (ae_of_all _ fun _ ↦ mem_eventPlus_iff)

/-- Combined statement of `thm_strategy2` for both `E_⊕` (`B ⊕ B`) and `E_+` (`B + B`). -/
theorem thm_strategy2 (p : ℕ → unitInterval) :
    (bernoulliProdMeasure p eventOplus ∈ ({0, 1} : Set ℝ≥0∞) ∧
        (bernoulliProdMeasure p eventOplus = 1 ↔ ∃ S, IsOplusStrategy p S)) ∧
      (bernoulliProdMeasure p eventPlus ∈ ({0, 1} : Set ℝ≥0∞) ∧
        (bernoulliProdMeasure p eventPlus = 1 ↔ ∃ S, IsPlusStrategy p S)) :=
  ⟨thm_strategy2_oplus p, thm_strategy2_plus p⟩

end StrategyTheorems

/-! ### 3. Deterministic Case (`p = 1_D`) and Strategy Witness Families -/

section DeterministicAndWitnesses

/-- Family of pairs `(U, V)` of finite subsets of `B₀` and `C₀`. -/
def pairsOf (B₀ C₀ : Set ℕ) : Set (Finset ℕ × Finset ℕ) :=
  {q : Finset ℕ × Finset ℕ | (q.1 : Set ℕ) ⊆ B₀ ∧ (q.2 : Set ℕ) ⊆ C₀}

lemma candX_pairsOf {B₀ C₀ : Set ℕ} (hC₀ : C₀ ⊆ posNatSet) {U V : Finset ℕ}
    (hU : (U : Set ℕ) ⊆ B₀) (hV : (V : Set ℕ) ⊆ C₀) :
    candX (pairsOf B₀ C₀) U V = C₀ \ (V : Set ℕ) := by
  ext x
  simp only [mem_candX_iff, pairsOf, Set.mem_ofPred_eq, Finset.coe_insert, Set.insert_subset_iff,
    Set.mem_sdiff, Finset.mem_coe]
  exact ⟨fun h ↦ ⟨h.2.2.2.1, h.2.1⟩, fun h ↦ ⟨hC₀ h.1, h.2, hU, h.1, hV⟩⟩

lemma candY_pairsOf {B₀ C₀ : Set ℕ} (hB₀ : B₀ ⊆ posNatSet) {U V : Finset ℕ}
    (hU : (U : Set ℕ) ⊆ B₀) (hV : (V : Set ℕ) ⊆ C₀) :
    candY (pairsOf B₀ C₀) U V = B₀ \ (U : Set ℕ) := by
  ext y
  simp only [mem_candY_iff, pairsOf, Set.mem_ofPred_eq, Finset.coe_insert, Set.insert_subset_iff,
    Set.mem_sdiff, Finset.mem_coe]
  exact ⟨fun h ↦ ⟨h.2.2.1.1, h.2.1⟩, fun h ↦ ⟨hB₀ h.1, h.2, ⟨h.1, hU⟩, hV⟩⟩

/-- `pairsOf B₀ C₀` is a `BC`-strategy whenever `B₀, C₀ ⊆ posNatSet` and the candidate weight sums
over `C₀ \ V` and `B₀ \ U` diverge for all finite `U ⊆ B₀` and `V ⊆ C₀`. -/
theorem isBCStrategy_pairsOf {p : ℕ → unitInterval} {B₀ C₀ : Set ℕ}
    (hB₀ : B₀ ⊆ posNatSet) (hC₀ : C₀ ⊆ posNatSet)
    (h : ∀ U V : Finset ℕ, (U : Set ℕ) ⊆ B₀ → (V : Set ℕ) ⊆ C₀ →
      weightSum p U (C₀ \ (V : Set ℕ)) = ∞ ∧ weightSum p V (B₀ \ (U : Set ℕ)) = ∞) :
    IsBCStrategy p (pairsOf B₀ C₀) := by
  refine ⟨fun _ hq ↦ ⟨hq.1.trans hB₀, hq.2.trans hC₀⟩, ⟨by simp, by simp⟩,
    fun U V ⟨hU, hV⟩ ↦ ?_⟩
  rw [candX_pairsOf hC₀ hU hV, candY_pairsOf hB₀ hU hV]
  exact h U V hU hV

/-- Family of finite subsets of `B₀`. -/
def setsOf (B₀ : Set ℕ) : Set (Finset ℕ) :=
  {U : Finset ℕ | (U : Set ℕ) ⊆ B₀}

lemma candSingle_setsOf {B₀ : Set ℕ} (hB₀ : B₀ ⊆ posNatSet) {U : Finset ℕ}
    (hU : (U : Set ℕ) ⊆ B₀) :
    candSingle (setsOf B₀) U = B₀ \ (U : Set ℕ) := by
  ext x
  simp only [mem_candSingle_iff, setsOf, Set.mem_ofPred_eq, Finset.coe_insert,
    Set.insert_subset_iff, Set.mem_sdiff, Finset.mem_coe]
  exact ⟨fun h ↦ ⟨h.2.2.1, h.2.1⟩, fun h ↦ ⟨hB₀ h.1, h.2, h.1, hU⟩⟩

/-- `setsOf B₀` is a single-set strategy (`⊕` or `+`) whenever `B₀ ⊆ posNatSet` and
`∑_{x ∈ B₀ \ U} w*_U(x) = ∞` for all finite `U ⊆ B₀`. -/
theorem isSingleStrategy_setsOf {p : ℕ → unitInterval} {plus : Bool} {B₀ : Set ℕ}
    (hB₀ : B₀ ⊆ posNatSet)
    (h : ∀ U : Finset ℕ, (U : Set ℕ) ⊆ B₀ →
      ∑' x : ℕ, (B₀ \ (U : Set ℕ)).indicator (weightStar p plus U) x = ∞) :
    IsSingleStrategy p plus (setsOf B₀) := by
  refine ⟨fun _ hU ↦ hU.trans hB₀, by simp [setsOf], fun U hU ↦ ?_⟩
  rw [candSingle_setsOf hB₀ hU]
  exact h U hU

/-- Deterministic indicator sequence `p = 1_D` valued in `unitInterval`. -/
noncomputable def indP (D : Set ℕ) : ℕ → unitInterval := fun n ↦ by
  classical exact if n ∈ D then 1 else 0

lemma probNat_indP_of_mem {D : Set ℕ} {n : ℕ} (hn1 : 1 ≤ n) (hn : n ∈ D) :
    probNat (indP D) n = 1 := by
  classical
  simp [hn1, indP, hn]

@[simp]
lemma probNat_indP_of_notMem {D : Set ℕ} {n : ℕ} (hn : n ∉ D) :
    probNat (indP D) n = 0 := by
  classical
  by_cases hn1 : 1 ≤ n <;> simp [probNat_def, hn1, indP, hn]

/-- Under `bernoulliProdMeasure (indP D)`, almost surely `randPosSet ω = D ∩ posNatSet`. -/
theorem ae_randPosSet_indP (D : Set ℕ) :
    ∀ᵐ ω ∂bernoulliProdMeasure (indP D), randPosSet ω = D ∩ posNatSet := by
  classical
  have h : ∀ n : ℕ, ∀ᵐ ω ∂bernoulliProdMeasure (indP D),
      n ∈ randPosSet ω ↔ n ∈ D ∩ posNatSet := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · exact ae_of_all _ fun _ ↦ by simp
    · have hn1 : 1 ≤ n := hnpos
      have hm : bernoulliProdMeasure (indP D) (cylNat {n}) = probNat (indP D) n := by
        rw [measure_cylNat, Finset.prod_singleton]
      by_cases hn : n ∈ D
      · have hcompl : bernoulliProdMeasure (indP D) (cylNat {n})ᶜ = 0 := by
          rw [prob_compl_eq_zero_iff (measurableSet_cylNat {n}), hm, probNat_indP_of_mem hn1 hn]
        refine (measure_eq_zero_iff_ae_notMem.mp hcompl).mono fun ω hω ↦ ?_
        simp only [Set.mem_compl_iff, not_not, mem_cylNat_iff, Finset.mem_singleton, forall_eq]
          at hω
        simp [hω, hn, hn1]
      · have hm0 : bernoulliProdMeasure (indP D) (cylNat {n}) = 0 :=
          hm.trans (probNat_indP_of_notMem hn)
        refine (measure_eq_zero_iff_ae_notMem.mp hm0).mono fun ω hω ↦ ?_
        simp only [mem_cylNat_iff, Finset.mem_singleton, forall_eq] at hω
        simp [hω, hn]
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact Set.ext hω

private lemma weightPos_indP_eq_one {D : Set ℕ} {U : Finset ℕ} {x : ℕ} (hx : 1 ≤ x)
    (h : ∀ u ∈ U, x + u ∈ D) :
    weightPos (indP D) U x = 1 := by
  rw [weightPos_def]
  exact Finset.prod_eq_one fun u hu ↦ probNat_indP_of_mem (by omega) (h u hu)

/-- **Deterministic `BC`-strategy characterization**: for `p = 1_D`, `p` admits a `BC`-strategy
(equivalently `P_{1_D}(E_{BC}) = 1`) iff `D` contains `B + C` for infinite `B, C ⊆ posNatSet`. -/
theorem strategy_deterministic (D : Set ℕ) :
    (∃ S, IsBCStrategy (indP D) S) ↔ HasPosSumset D := by
  constructor
  · intro h
    have hae := (thm_strategy_ae (indP D)).2.mpr h
    obtain ⟨ω, h1, h2⟩ := (hae.and (ae_randPosSet_indP D)).exists
    rw [h2] at h1
    exact h1.mono Set.inter_subset_left
  · intro hD
    rw [hasPosSumset_def] at hD
    rcases hD with ⟨B, C, hBp, hCp, hB, hC, hBC⟩
    refine ⟨pairsOf B C, isBCStrategy_pairsOf hBp hCp fun U V hU hV ↦ ⟨?_, ?_⟩⟩
    · rw [weightSum_def]
      refine tsum_indicator_eq_top (hC.sdiff V.finite_toSet) one_ne_zero fun x hx ↦ ?_
      have hx1 : 1 ≤ x := hCp hx.1
      rw [weightPos_indP_eq_one hx1 fun u hu ↦ ?_]
      rw [add_comm]
      exact hBC ⟨u, hU hu, x, hx.1, rfl⟩
    · rw [weightSum_def]
      refine tsum_indicator_eq_top (hB.sdiff U.finite_toSet) one_ne_zero fun y hy ↦ ?_
      have hy1 : 1 ≤ y := hBp hy.1
      rw [weightPos_indP_eq_one hy1 fun v hv ↦ hBC ⟨y, hy.1, v, hV hv, rfl⟩]

private lemma singleStrategy_deterministic (plus : Bool) (D : Set ℕ) :
    (∃ S, IsSingleStrategy (indP D) plus S) ↔ HasPosSingle plus D := by
  constructor
  · intro h
    have hae := (thm_singleStrategy_ae (indP D) plus).2.mpr h
    obtain ⟨ω, h1, h2⟩ := (hae.and (ae_randPosSet_indP D)).exists
    rw [h2] at h1
    rcases h1 with ⟨B, hBp, hB, hBB, hpl⟩
    exact ⟨B, hBp, hB, hBB.trans Set.inter_subset_left,
      fun hp b hb ↦ (hpl hp b hb).1⟩
  · rintro ⟨B, hBp, hB, hBB, h2⟩
    refine ⟨setsOf B, isSingleStrategy_setsOf hBp fun U hU ↦ ?_⟩
    refine tsum_indicator_eq_top (hB.sdiff U.finite_toSet) one_ne_zero fun x hx ↦ ?_
    have hx1 : 1 ≤ x := hBp hx.1
    have hw : weightPos (indP D) U x = 1 := weightPos_indP_eq_one hx1 fun u hu ↦
      hBB ⟨x, hx.1, u, hU hu, fun e ↦ hx.2 (e ▸ hu), rfl⟩
    cases plus
    · simp [weightStar, hw]
    · have h2x : 2 * x ∈ D := h2 rfl x hx.1
      simp [weightStar, hw, probNat_indP_of_mem (by omega) h2x]

/-- **Deterministic `⊕`-strategy characterization**: for `p = 1_D`, `p` admits an `⊕`-strategy iff
`D` contains `B ⊕ B` for an infinite `B ⊆ posNatSet`. -/
theorem strategy_deterministic_oplus (D : Set ℕ) :
    (∃ S, IsOplusStrategy (indP D) S) ↔ HasPosOplus D := by
  simp only [isOplusStrategy_def, ← hasPosSingle_false]
  exact singleStrategy_deterministic false D

/-- **Deterministic `+`-strategy characterization**: for `p = 1_D`, `p` admits a `+`-strategy iff
`D` contains `B + B` for an infinite `B ⊆ posNatSet`. -/
theorem strategy_deterministic_plus (D : Set ℕ) :
    (∃ S, IsPlusStrategy (indP D) S) ↔ HasPosPlus D := by
  simp only [isPlusStrategy_def, ← hasPosSingle_true]
  exact singleStrategy_deterministic true D

end DeterministicAndWitnesses

/-! ### 4. Binary Two-Bit Separation Example (`ex_oplus`) -/

section BinaryOplusExample

/-- Set `D = {2^i + 2^j : 0 ≤ i < j}` of positive integers having binary weight `2`. -/
def twoBitSumSet : Set ℕ :=
  {n : ℕ | ∃ i j : ℕ, i < j ∧ n = 2 ^ i + 2 ^ j}

private lemma sum_two_pow_lt {t : Finset ℕ} {M : ℕ} (ht : ∀ i ∈ t, i < M) :
    ∑ i ∈ t, 2 ^ i < 2 ^ M := by
  have hgeom : ∀ k : ℕ, ∑ i ∈ Finset.range k, 2 ^ i < 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have hsub : t ⊆ Finset.range M := fun i hi ↦ Finset.mem_range.mpr (ht i hi)
  exact (Finset.sum_le_sum_of_subset hsub).trans_lt (hgeom M)

private lemma sum_two_pow_inj {s t : Finset ℕ} (h : ∑ i ∈ s, 2 ^ i = ∑ i ∈ t, 2 ^ i) :
    s = t := by
  by_contra hne
  have hsd : ((s \ t) ∪ (t \ s)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp.1)
      (Finset.sdiff_eq_empty_iff_subset.mp hemp.2))
  set M : ℕ := ((s \ t) ∪ (t \ s)).max' hsd
  have hM_mem := ((s \ t) ∪ (t \ s)).max'_mem hsd
  have h_eq_diff : ∑ i ∈ s \ t, 2 ^ i = ∑ i ∈ t \ s, 2 ^ i := by
    have hs : ∑ i ∈ s \ t, 2 ^ i + ∑ i ∈ s ∩ t, 2 ^ i = ∑ i ∈ s, 2 ^ i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]
    have ht : ∑ i ∈ t \ s, 2 ^ i + ∑ i ∈ t ∩ s, 2 ^ i = ∑ i ∈ t, 2 ^ i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter t s), Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at ht
    omega
  rcases Finset.mem_union.mp hM_mem with hMs | hMt
  · have hlt : ∑ i ∈ t \ s, 2 ^ i < 2 ^ M := sum_two_pow_lt fun i hi ↦ by
      have hle : i ≤ M := Finset.le_max' _ i (Finset.mem_union_right _ hi)
      have hneM : i ≠ M := by
        rintro rfl
        exact (Finset.mem_sdiff.mp hMs).2 (Finset.mem_sdiff.mp hi).1
      omega
    have hge : 2 ^ M ≤ ∑ i ∈ s \ t, 2 ^ i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hMs
    omega
  · have hlt : ∑ i ∈ s \ t, 2 ^ i < 2 ^ M := sum_two_pow_lt fun i hi ↦ by
      have hle : i ≤ M := Finset.le_max' _ i (Finset.mem_union_left _ hi)
      have hneM : i ≠ M := by
        rintro rfl
        exact (Finset.mem_sdiff.mp hMt).2 (Finset.mem_sdiff.mp hi).1
      omega
    have hge : 2 ^ M ≤ ∑ i ∈ t \ s, 2 ^ i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hMt
    omega

private lemma notMem_twoBitSumSet {s : Finset ℕ} (hs : s.card ≠ 2) :
    ∑ i ∈ s, 2 ^ i ∉ twoBitSumSet := by
  rintro ⟨i, j, hij, heq⟩
  have hst : s = {i, j} := sum_two_pow_inj (by rw [heq, Finset.sum_pair hij.ne])
  rw [hst, Finset.card_pair hij.ne] at hs
  exact hs rfl

private lemma half_of_two_mul_mem_twoBitSumSet {b : ℕ} (h : 2 * b ∈ twoBitSumSet) :
    ∃ a c : ℕ, a < c ∧ b = 2 ^ a + 2 ^ c := by
  obtain ⟨i, j, hij, heq⟩ := h
  obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = j' + 1 := ⟨j - 1, by omega⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [pow_succ] at heq
    omega
  · obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i = i' + 1 := ⟨i - 1, by omega⟩
    refine ⟨i', j', by omega, ?_⟩
    rw [pow_succ, pow_succ] at heq
    omega

/-- **Binary separation example (`ex_oplus`)**: for `D = {2^i + 2^j : 0 ≤ i < j}`, `B = {2^i}`
satisfies `B ⊆ posNatSet` and `B ⊕ B ⊆ D`, whereas no infinite `B ⊆ posNatSet` (nor any infinite
`B ⊆ ℕ`) satisfies `B + B ⊆ D`. Consequently `indP D` admits an `⊕`-strategy (`P_{1_D}(E_⊕) = 1`)
but no `+`-strategy (`P_{1_D}(E_+) = 0`). -/
theorem ex_oplus :
    HasPosOplus twoBitSumSet ∧
      ¬ HasPosPlus twoBitSumSet ∧
      ¬ (∃ B : Set ℕ, B.Infinite ∧ B + B ⊆ twoBitSumSet) ∧
      (∃ S, IsOplusStrategy (indP twoBitSumSet) S) ∧
      ¬ (∃ S, IsPlusStrategy (indP twoBitSumSet) S) := by
  have h1 : HasPosOplus twoBitSumSet := by
    rw [hasPosOplus_def]
    refine ⟨Set.range (2 ^ ·), ?_,
      Set.infinite_range_of_injective (Nat.pow_right_injective le_rfl), ?_⟩
    · rintro _ ⟨i, rfl⟩
      rw [mem_posNatSet_iff]
      exact Nat.one_le_two_pow
    · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hne, rfl⟩
      rcases lt_or_gt_of_ne (fun h : i = j ↦ hne (by rw [h])) with h | h
      · exact ⟨i, j, h, rfl⟩
      · exact ⟨j, i, h, add_comm _ _⟩
  have h2_unres : ¬ (∃ B : Set ℕ, B.Infinite ∧ B + B ⊆ twoBitSumSet) := by
    rintro ⟨B, hB, hBB⟩
    have hform : ∀ b ∈ B, ∃ a c : ℕ, a < c ∧ b = 2 ^ a + 2 ^ c := fun b hb ↦
      half_of_two_mul_mem_twoBitSumSet (hBB ⟨b, hb, b, hb, by ring⟩)
    choose! lo hi hlh hb using hform
    obtain ⟨b0, hb0⟩ := hB.nonempty
    set c : ℕ := hi b0
    have hlo : ∀ b ∈ B, lo b ≤ c := by
      intro b hbB
      by_contra hgt
      push Not at hgt
      have hmem := hBB ⟨b0, hb0, b, hbB, rfl⟩
      have h1' := hlh b0 hb0
      have h2' := hlh b hbB
      have heq : b0 + b = ∑ i ∈ ({lo b0, c, lo b, hi b} : Finset ℕ), 2 ^ i := by
        rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_pair (by omega)]
        conv_lhs => rw [hb b0 hb0, hb b hbB]
        ring
      have hcard : ({lo b0, c, lo b, hi b} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
      change b0 + b ∈ twoBitSumSet at hmem
      rw [heq] at hmem
      exact notMem_twoBitSumSet (by rw [hcard]; decide) hmem
    set B' : Set ℕ := {b ∈ B | 2 ^ (c + 2) ≤ b}
    have hB' : B'.Infinite := by
      have heqB : B' = B \ {b : ℕ | b < 2 ^ (c + 2)} := by
        ext b
        simp only [B', Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
      rw [heqB]
      exact hB.sdiff (Set.finite_lt_nat _)
    have hhi : ∀ b ∈ B', c + 2 ≤ hi b := by
      rintro b ⟨hbB, hbig⟩
      by_contra hlt
      push Not at hlt
      have hp1 : 2 ^ lo b ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (hlo b hbB)
      have hp2 : 2 ^ hi b ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hb b hbB] at hbig
      rw [pow_succ] at hp2
      rw [pow_succ, pow_succ] at hbig
      have := Nat.two_pow_pos c
      omega
    obtain ⟨b1, hb1, b2, hb2, hne, he⟩ := hB'.exists_ne_map_eq_of_mapsTo
      (f := lo) (t := Set.Iic c) (fun b hb ↦ hlo b hb.1) (Set.finite_Iic c)
    have hh : hi b1 ≠ hi b2 := fun h ↦ hne (by rw [hb b1 hb1.1, hb b2 hb2.1, he, h])
    have hmem := hBB ⟨b1, hb1.1, b2, hb2.1, rfl⟩
    have hl1 := hhi b1 hb1
    have hl2 := hhi b2 hb2
    have hlo1 := hlo b1 hb1.1
    have heq : b1 + b2 = ∑ i ∈ ({lo b1 + 1, hi b1, hi b2} : Finset ℕ), 2 ^ i := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_pair hh]
      conv_lhs => rw [hb b1 hb1.1, hb b2 hb2.1]
      rw [he]
      ring
    have hcard : ({lo b1 + 1, hi b1, hi b2} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair hh]
    change b1 + b2 ∈ twoBitSumSet at hmem
    rw [heq] at hmem
    exact notMem_twoBitSumSet (by rw [hcard]; decide) hmem
  have h2 : ¬ HasPosPlus twoBitSumSet := by
    rw [hasPosPlus_def]
    rintro ⟨B, _, hB, hBB⟩
    exact h2_unres ⟨B, hB, hBB⟩
  exact ⟨h1, h2, h2_unres, (strategy_deterministic_oplus twoBitSumSet).mpr h1,
    fun h ↦ h2 ((strategy_deterministic_plus twoBitSumSet).mp h)⟩

end BinaryOplusExample

end Papers.arxiv_2610_39637

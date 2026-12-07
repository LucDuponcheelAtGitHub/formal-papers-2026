module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borga, Victor Dubach, "The longest
   increasing subsequences of Luce permutations and permutons", arXiv:2610.30382,
   https://arxiv.org/abs/2610.30382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.IncreasingSubsequence.Basic
public import PaperLib.Probability.Permuton.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Core Definitions for Luce Permutations, Permutons, and Longest Increasing Subsequences

This module establishes the foundational definitions and basic API for the formalization of
Borga and Dubach, *The longest increasing subsequences of Luce permutations and permutons*
(`arXiv:2610.30382`). It builds directly on canonical shared carriers from `Mathlib`, `TauCeti`,
and `PaperLib` (`Equiv.Perm.lis`, `ProbabilityTheory.Permuton`, `ProbabilityTheory.expMeasure`,
`ProbabilityTheory.unitUniformMeasure`, `ProbabilityTheory.finPointPerm`).
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f)
    (k : Fin n) : f k = k := by
  have hle : ∀ m : ℕ, (hm : m < n) → m ≤ (f ⟨m, hm⟩).val := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 : m ≤ (f ⟨m, Nat.lt_of_succ_lt hm⟩).val := ih (Nat.lt_of_succ_lt hm)
      have h2 : (f ⟨m, Nat.lt_of_succ_lt hm⟩).val < (f ⟨m + 1, hm⟩).val :=
        hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      omega
  have hge : ∀ d : ℕ, ∀ (k : Fin n), n - 1 - k.val ≤ d → (f k).val ≤ k.val := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hk1 : k.val = n - 1 := by omega
      have hlt := (f k).isLt
      omega
    | succ d ih =>
      intro k hk
      by_cases hlast : k.val = n - 1
      · have hlt := (f k).isLt; omega
      · have hksucc : k.val + 1 < n := by omega
        let k' : Fin n := ⟨k.val + 1, hksucc⟩
        have hk'val : k'.val = k.val + 1 := rfl
        have hstep := ih k' (by omega)
        have hlt : (f k).val < (f k').val :=
          hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.val))
        omega
  exact Fin.ext (le_antisymm (hge (n - 1 - k.val) k le_rfl) (hle k.val k.isLt))

/-! ### Induced Permutations and Sequence LIS -/

/-- The permutation in $\mathfrak{S}_n$ induced by a real tuple $y : \mathrm{Fin}\, n \to
\mathbb{R}$, mapping each index to its rank (`(Tuple.sort y)⁻¹`), matching
`ProbabilityTheory.finPointPerm` when the $x$-coordinates are in increasing order. -/
noncomputable def inducedPerm {n : ℕ} (y : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  (Tuple.sort y)⁻¹

lemma inducedPerm_def {n : ℕ} (y : Fin n → ℝ) :
    inducedPerm y = (Tuple.sort y)⁻¹ := by rfl

@[simp]
lemma inducedPerm_symm {n : ℕ} (y : Fin n → ℝ) :
    (inducedPerm y).symm = Tuple.sort y := by rfl

@[simp]
lemma inducedPerm_inv {n : ℕ} (y : Fin n → ℝ) :
    (inducedPerm y)⁻¹ = Tuple.sort y := by rfl

/-- When $y$ is injective, `inducedPerm y` preserves strict order:
`inducedPerm y i < inducedPerm y j ↔ y i < y j`. -/
theorem inducedPerm_lt_iff {n : ℕ} {y : Fin n → ℝ} (hy : Function.Injective y) (i j : Fin n) :
    inducedPerm y i < inducedPerm y j ↔ y i < y j := by
  have hsm : StrictMono (y ∘ Tuple.sort y) :=
    (Tuple.monotone_sort y).strictMono_of_injective (hy.comp (Tuple.sort y).injective)
  have h1 : y i = (y ∘ Tuple.sort y) (inducedPerm y i) := by
    simp [inducedPerm_def]
  have h2 : y j = (y ∘ Tuple.sort y) (inducedPerm y j) := by
    simp [inducedPerm_def]
  rw [h1, h2, hsm.lt_iff_lt]

/-- When $y$ is injective, `inducedPerm y = σ` iff $y \circ \sigma^{-1}$ is strictly increasing. -/
theorem inducedPerm_eq_iff {n : ℕ} {y : Fin n → ℝ} (hy : Function.Injective y)
    (σ : Equiv.Perm (Fin n)) :
    inducedPerm y = σ ↔ StrictMono (fun k ↦ y (σ⁻¹ k)) := by
  constructor
  · rintro rfl
    exact (Tuple.monotone_sort y).strictMono_of_injective (hy.comp (Tuple.sort y).injective)
  · intro hsm
    have hsort : Tuple.sort y = σ⁻¹ := by
      have h1 : StrictMono (y ∘ Tuple.sort y) :=
        (Tuple.monotone_sort y).strictMono_of_injective (hy.comp (Tuple.sort y).injective)
      have hcomp : StrictMono (fun k ↦ y (σ⁻¹ ((σ * Tuple.sort y) k))) := by
        convert h1 using 1
        ext k
        simp [Function.comp]
      have hmono : StrictMono (fun k ↦ (σ * Tuple.sort y : Equiv.Perm (Fin n)) k) := fun a b hab ↦
        hsm.lt_iff_lt.mp (hcomp hab)
      have hid : (σ * Tuple.sort y : Equiv.Perm (Fin n)) = 1 := by
        ext k
        exact congrArg Fin.val (strictMono_fin_eq_id hmono k)
      exact eq_inv_of_mul_eq_one_right hid
    rw [inducedPerm_def, hsort, inv_inv]

/-- Applying a strictly increasing function $g : \mathbb{R} \to \mathbb{R}$ does not change
`inducedPerm` on injective tuples. -/
theorem inducedPerm_comp_strictMono {n : ℕ} {y : Fin n → ℝ} (hy : Function.Injective y)
    {g : ℝ → ℝ} (hg : StrictMono g) :
    inducedPerm (g ∘ y) = inducedPerm y := by
  rw [inducedPerm_eq_iff (hg.injective.comp hy)]
  have hsm : StrictMono (fun k ↦ y ((inducedPerm y)⁻¹ k)) :=
    (inducedPerm_eq_iff hy (inducedPerm y)).mp rfl
  exact hg.comp hsm

/-- When the $x$-coordinates of a planar point tuple $X$ are strictly increasing,
`finPointPerm X = inducedPerm (Prod.snd ∘ X)`. -/
theorem finPointPerm_eq_inducedPerm_of_strictMono {n : ℕ} {X : Fin n → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (X i).1)) :
    finPointPerm X = inducedPerm (fun i ↦ (X i).2) := by
  have hsort : Tuple.sort (fun i ↦ (X i).1) = 1 := by
    have h1 : StrictMono ((fun i ↦ (X i).1) ∘ Tuple.sort (fun i ↦ (X i).1)) :=
      (Tuple.monotone_sort _).strictMono_of_injective (hx.injective.comp (Tuple.sort _).injective)
    have hmono : StrictMono (fun k ↦ (Tuple.sort (fun i ↦ (X i).1)) k) := fun a b hab ↦
      hx.lt_iff_lt.mp (h1 hab)
    ext k
    exact congrArg Fin.val (strictMono_fin_eq_id hmono k)
  rw [finPointPerm_def, hsort, mul_one, inducedPerm_def]

/-- Measurability of `inducedPerm` into `Equiv.Perm (Fin n)` with any measurable space structure. -/
theorem measurable_inducedPerm {n : ℕ} {m : MeasurableSpace (Equiv.Perm (Fin n))} :
    @Measurable _ _ _ m (inducedPerm : (Fin n → ℝ) → Equiv.Perm (Fin n)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := m
  have hX : Measurable (fun y : Fin n → ℝ ↦ fun i : Fin n ↦ ((i : ℝ), y i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
  have hcomp : (inducedPerm : (Fin n → ℝ) → Equiv.Perm (Fin n)) =
      fun y ↦ finPointPerm (fun i : Fin n ↦ ((i : ℝ), y i)) := by
    funext y
    have hx : StrictMono (fun i : Fin n ↦ ((i : ℝ), y i).1) := fun a b hab ↦
      Nat.cast_lt.mpr hab
    exact (finPointPerm_eq_inducedPerm_of_strictMono hx).symm
  rw [hcomp]
  exact measurable_finPointPerm.comp hX

/-- Length of the longest strictly increasing subsequence of a real tuple $y : \mathrm{Fin}\, n \to
\mathbb{R}$. -/
noncomputable def seqLIS {n : ℕ} (y : Fin n → ℝ) : ℕ :=
  by classical
  exact (Finset.univ.filter fun s : Finset (Fin n) ↦
    StrictMonoOn y (s : Set (Fin n))).sup Finset.card

lemma seqLIS_def {n : ℕ} (y : Fin n → ℝ) :
    seqLIS y = by classical
      exact (Finset.univ.filter fun s : Finset (Fin n) ↦
        StrictMonoOn y (s : Set (Fin n))).sup Finset.card := by rfl

theorem card_le_seqLIS {n : ℕ} {y : Fin n → ℝ} {s : Finset (Fin n)}
    (hs : StrictMonoOn y (s : Set (Fin n))) :
    s.card ≤ seqLIS y := by
  classical
  rw [seqLIS_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

theorem exists_card_eq_seqLIS {n : ℕ} (y : Fin n → ℝ) :
    ∃ s : Finset (Fin n), StrictMonoOn y (s : Set (Fin n)) ∧ s.card = seqLIS y := by
  classical
  have hne : (Finset.univ.filter fun s : Finset (Fin n) ↦
      StrictMonoOn y (s : Set (Fin n))).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp [StrictMonoOn]⟩⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨s, (Finset.mem_filter.mp hs).2, hmax.symm⟩

theorem seqLIS_le {n : ℕ} {y : Fin n → ℝ} {k : ℕ}
    (h : ∀ s : Finset (Fin n), StrictMonoOn y (s : Set (Fin n)) → s.card ≤ k) :
    seqLIS y ≤ k := by
  obtain ⟨s, hs, hcard⟩ := exists_card_eq_seqLIS y
  exact hcard ▸ h s hs

theorem seqLIS_le_card {n : ℕ} (y : Fin n → ℝ) : seqLIS y ≤ n :=
  seqLIS_le fun s _ ↦ s.card_le_univ.trans (by simp)

theorem seqLIS_eq_lis_inducedPerm {n : ℕ} {y : Fin n → ℝ} (hy : Function.Injective y) :
    seqLIS y = (inducedPerm y).lis := by
  apply le_antisymm
  · refine seqLIS_le fun s hs ↦ Equiv.Perm.card_le_lis fun a ha b hb hab ↦ ?_
    exact (inducedPerm_lt_iff hy a b).mpr (hs ha hb hab)
  · refine Equiv.Perm.lis_le fun s hs ↦ card_le_seqLIS fun a ha b hb hab ↦ ?_
    exact (inducedPerm_lt_iff hy a b).mp (hs ha hb hab)

theorem seqLIS_comp_strictMono {n : ℕ} (y : Fin n → ℝ) {g : ℝ → ℝ} (hg : StrictMono g) :
    seqLIS (g ∘ y) = seqLIS y := by
  apply le_antisymm
  · refine seqLIS_le fun s hs ↦ card_le_seqLIS fun a ha b hb hab ↦ hg.lt_iff_lt.mp (hs ha hb hab)
  · refine seqLIS_le fun s hs ↦ card_le_seqLIS fun a ha b hb hab ↦ hg (hs ha hb hab)

theorem seqLIS_finPoint_eq {n : ℕ} {X : Fin n → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (X i).1)) :
    finPointLIS X = seqLIS (fun i ↦ (X i).2) := by
  apply le_antisymm
  · obtain ⟨s, hs, hcard⟩ := exists_planarIncreasingFinset_card_eq X
    rw [← hcard]
    refine card_le_seqLIS fun a ha b hb hab ↦ ?_
    rcases (isPlanarIncreasingFinset_iff X s).mp hs a ha b hb hab.ne with h | h
    · exact h.2
    · exact absurd (hx hab) (not_lt_of_gt h.1)
  · obtain ⟨s, hs, hcard⟩ := exists_card_eq_seqLIS (fun i ↦ (X i).2)
    rw [← hcard]
    refine card_le_finPointLIS ((isPlanarIncreasingFinset_iff X s).mpr fun a ha b hb hab ↦ ?_)
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact Or.inl ⟨hx hlt, hs ha hb hlt⟩
    · exact Or.inr ⟨hx hlt, hs hb ha hlt⟩

/-- Measurability of `seqLIS` on `Fin n → ℝ`. -/
theorem measurable_seqLIS {n : ℕ} : Measurable (seqLIS : (Fin n → ℝ) → ℕ) := by
  have hX : Measurable (fun y : Fin n → ℝ ↦ fun i : Fin n ↦ ((i : ℝ), y i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
  have hcomp : (seqLIS : (Fin n → ℝ) → ℕ) =
      fun y ↦ finPointLIS (fun i : Fin n ↦ ((i : ℝ), y i)) := by
    funext y
    have hx : StrictMono (fun i : Fin n ↦ ((i : ℝ), y i).1) := fun a b hab ↦
      Nat.cast_lt.mpr hab
    exact (seqLIS_finPoint_eq hx).symm
  rw [hcomp]
  exact measurable_finPointLIS.comp hX

/-- Bounded differences property of `seqLIS`: changing a single coordinate changes `seqLIS` by
at most $1$. -/
theorem abs_seqLIS_update_sub_le_one {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (v : ℝ) :
    |(seqLIS (Function.update y i v) : ℝ) - (seqLIS y : ℝ)| ≤ 1 := by
  have hstep : ∀ (a b : Fin n → ℝ), (∀ j, j ≠ i → a j = b j) → seqLIS a ≤ seqLIS b + 1 := by
    intro a b hab
    obtain ⟨s, hs, hcard⟩ := exists_card_eq_seqLIS a
    have hsub : StrictMonoOn b ((s.erase i : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y' hy' hxy
      have hx' := Finset.mem_erase.mp hx
      have hy'' := Finset.mem_erase.mp hy'
      rw [← hab x hx'.1, ← hab y' hy''.1]
      exact hs hx'.2 hy''.2 hxy
    have hle : (s.erase i).card ≤ seqLIS b := card_le_seqLIS hsub
    have hce : s.card ≤ (s.erase i).card + 1 := by
      by_cases hi : i ∈ s
      · rw [Finset.card_erase_add_one hi]
      · rw [Finset.erase_eq_of_notMem hi]; omega
    omega
  have h1 : seqLIS (Function.update y i v) ≤ seqLIS y + 1 :=
    hstep _ _ fun j hj ↦ Function.update_of_ne hj v y
  have h2 : seqLIS y ≤ seqLIS (Function.update y i v) + 1 :=
    hstep _ _ fun j hj ↦ (Function.update_of_ne hj v y).symm
  rw [abs_le]
  constructor <;> [have := Nat.cast_le (α := ℝ).mpr h2; have := Nat.cast_le (α := ℝ).mpr h1] <;>
    push_cast at this <;> linarith

/-- Subpermutation induced by restricting a tuple $y : \mathrm{Fin}\, n \to \mathbb{R}$ to a
subset $S \subseteq \mathrm{Fin}\, n$ (ordered by its natural order embedding). -/
noncomputable def restrictTuple {n : ℕ} (y : Fin n → ℝ) (S : Finset (Fin n)) : Fin S.card → ℝ :=
  fun k ↦ y (S.orderEmbOfFin rfl k)

lemma restrictTuple_apply {n : ℕ} (y : Fin n → ℝ) (S : Finset (Fin n)) (k : Fin S.card) :
    restrictTuple y S k = y (S.orderEmbOfFin rfl k) := by rfl

/-- The subpermutation $\mathrm{Perm}\{\sigma(i) : i \in S\}$ of $\sigma \in \mathfrak{S}_n$
induced by a subset of indices $S \subseteq \mathrm{Fin}\, n$. -/
noncomputable def subPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Equiv.Perm (Fin S.card) :=
  inducedPerm (restrictTuple (fun i ↦ (σ i : ℝ)) S)

lemma subPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    subPerm σ S = inducedPerm (restrictTuple (fun i ↦ (σ i : ℝ)) S) := by rfl

/-- The LIS of a subset of entries $\{y_i : i \in S\}$ of a real tuple. -/
noncomputable def restrictedTupleLIS {n : ℕ} (y : Fin n → ℝ) (S : Finset (Fin n)) : ℕ :=
  seqLIS (restrictTuple y S)

lemma restrictedTupleLIS_def {n : ℕ} (y : Fin n → ℝ) (S : Finset (Fin n)) :
    restrictedTupleLIS y S = seqLIS (restrictTuple y S) := by rfl

/-- The LIS of a subpermutation $\{\sigma(i) : i \in S\}$. -/
noncomputable def restrictedLIS {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : ℕ :=
  (subPerm σ S).lis

lemma restrictedLIS_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    restrictedLIS σ S = (subPerm σ S).lis := by rfl

theorem restrictedLIS_eq_restrictedTupleLIS {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    restrictedLIS σ S = restrictedTupleLIS (fun i ↦ (σ i : ℝ)) S := by
  have hinj : Function.Injective (restrictTuple (fun i ↦ (σ i : ℝ)) S) := by
    intro a b hab
    have h1 : (σ (S.orderEmbOfFin rfl a) : ℕ) = (σ (S.orderEmbOfFin rfl b) : ℕ) :=
      Nat.cast_injective hab
    exact (S.orderEmbOfFin rfl).injective (σ.injective (Fin.ext h1))
  rw [restrictedLIS_def, subPerm_def, ← seqLIS_eq_lis_inducedPerm hinj, restrictedTupleLIS_def]

/-- For an injective real tuple $y$, restricting `inducedPerm y` to $S$ agrees with
`inducedPerm (restrictTuple y S)`. -/
theorem subPerm_inducedPerm {n : ℕ} {y : Fin n → ℝ} (hy : Function.Injective y)
    (S : Finset (Fin n)) :
    subPerm (inducedPerm y) S = inducedPerm (restrictTuple y S) := by
  have hinj1 : Function.Injective (restrictTuple (fun i ↦ ((inducedPerm y i : ℕ) : ℝ)) S) := by
    intro a b hab
    have h1 : (inducedPerm y (S.orderEmbOfFin rfl a) : ℕ) =
        (inducedPerm y (S.orderEmbOfFin rfl b) : ℕ) := Nat.cast_injective hab
    exact (S.orderEmbOfFin rfl).injective ((inducedPerm y).injective (Fin.ext h1))
  have hinj2 : Function.Injective (restrictTuple y S) :=
    hy.comp (S.orderEmbOfFin rfl).injective
  rw [subPerm_def, inducedPerm_eq_iff hinj1]
  have hsm := (inducedPerm_eq_iff hinj2 _).mp rfl
  intro a b hab
  simp only [restrictTuple_apply, Nat.cast_lt]
  have hlt : inducedPerm y (S.orderEmbOfFin rfl ((inducedPerm (restrictTuple y S))⁻¹ a)) <
      inducedPerm y (S.orderEmbOfFin rfl ((inducedPerm (restrictTuple y S))⁻¹ b)) := by
    rw [inducedPerm_lt_iff hy]
    exact hsm hab
  exact hlt

/-- Monotonicity of `restrictedTupleLIS` in the index subset $S$. -/
theorem restrictedTupleLIS_mono {n : ℕ} (y : Fin n → ℝ) {S T : Finset (Fin n)} (hST : S ⊆ T) :
    restrictedTupleLIS y S ≤ restrictedTupleLIS y T := by
  obtain ⟨s, hs, hcard⟩ := exists_card_eq_seqLIS (restrictTuple y S)
  rw [restrictedTupleLIS_def, ← hcard]
  have hmem : ∀ k : Fin S.card, S.orderEmbOfFin rfl k ∈ T := fun k ↦
    hST (Finset.orderEmbOfFin_mem S rfl k)
  let f : Fin S.card → Fin T.card := fun k ↦
    (T.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl k, hmem k⟩
  have hf_sm : StrictMono f := by
    intro a b hab
    exact (T.orderIsoOfFin rfl).symm.strictMono ((S.orderEmbOfFin rfl).strictMono hab)
  have hf_val : ∀ k, T.orderEmbOfFin rfl (f k) = S.orderEmbOfFin rfl k := fun k ↦ by
    change ((T.orderIsoOfFin rfl) ((T.orderIsoOfFin rfl).symm
      ⟨S.orderEmbOfFin rfl k, hmem k⟩) : Fin n) = S.orderEmbOfFin rfl k
    simp
  rw [← Finset.card_image_of_injective s hf_sm.injective]
  refine card_le_seqLIS fun x hx z hz hxz ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
  have hab : a < b := hf_sm.lt_iff_lt.mp hxz
  rw [restrictTuple_apply, restrictTuple_apply, hf_val a, hf_val b]
  exact hs ha hb hab

/-- Subadditivity of `restrictedTupleLIS` over unions of index subsets. -/
theorem restrictedTupleLIS_union_le {n : ℕ} (y : Fin n → ℝ) (S T : Finset (Fin n)) :
    restrictedTupleLIS y (S ∪ T) ≤ restrictedTupleLIS y S + restrictedTupleLIS y T := by
  classical
  obtain ⟨s, hs, hcard⟩ := exists_card_eq_seqLIS (restrictTuple y (S ∪ T))
  rw [restrictedTupleLIS_def, ← hcard]
  let s₁ := s.filter fun k ↦ (S ∪ T).orderEmbOfFin rfl k ∈ S
  let s₂ := s.filter fun k ↦ (S ∪ T).orderEmbOfFin rfl k ∉ S
  have hpart : s.card = s₁.card + s₂.card :=
    (Finset.card_filter_add_card_filter_not (s := s)
      (p := fun k ↦ (S ∪ T).orderEmbOfFin rfl k ∈ S)).symm
  rw [hpart]
  have hbound : ∀ (U : Finset (Fin n)) (u : Finset (Fin (S ∪ T).card)),
      u ⊆ s → (∀ k ∈ u, (S ∪ T).orderEmbOfFin rfl k ∈ U) → u.card ≤ restrictedTupleLIS y U := by
    intro U u hus huU
    let g : {k // k ∈ u} → Fin U.card := fun k ↦
      (U.orderIsoOfFin rfl).symm ⟨(S ∪ T).orderEmbOfFin rfl k.1, huU k.1 k.2⟩
    have hg_inj : Function.Injective g := by
      intro a b hab
      have h1 : (⟨(S ∪ T).orderEmbOfFin rfl a.1, huU a.1 a.2⟩ : {x // x ∈ U}) =
          ⟨(S ∪ T).orderEmbOfFin rfl b.1, huU b.1 b.2⟩ :=
        (U.orderIsoOfFin rfl).symm.injective hab
      have h2 : (S ∪ T).orderEmbOfFin rfl a.1 = (S ∪ T).orderEmbOfFin rfl b.1 :=
        congrArg (fun x : {x // x ∈ U} ↦ (x : Fin n)) h1
      exact Subtype.ext ((S ∪ T).orderEmbOfFin rfl |>.injective h2)
    let t : Finset (Fin U.card) := u.attach.image g
    have ht_card : t.card = u.card := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach]
    rw [← ht_card, restrictedTupleLIS_def]
    refine card_le_seqLIS fun x hx z hz hxz ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨b, -, rfl⟩
    have heUa : U.orderEmbOfFin rfl (g a) = (S ∪ T).orderEmbOfFin rfl a.1 := by
      change ((U.orderIsoOfFin rfl) ((U.orderIsoOfFin rfl).symm
        ⟨(S ∪ T).orderEmbOfFin rfl a.1, _⟩) : Fin n) = (S ∪ T).orderEmbOfFin rfl a.1
      rw [OrderIso.apply_symm_apply]
    have heUb : U.orderEmbOfFin rfl (g b) = (S ∪ T).orderEmbOfFin rfl b.1 := by
      change ((U.orderIsoOfFin rfl) ((U.orderIsoOfFin rfl).symm
        ⟨(S ∪ T).orderEmbOfFin rfl b.1, _⟩) : Fin n) = (S ∪ T).orderEmbOfFin rfl b.1
      rw [OrderIso.apply_symm_apply]
    have hab : a.1 < b.1 := by
      have hlt : (S ∪ T).orderEmbOfFin rfl a.1 < (S ∪ T).orderEmbOfFin rfl b.1 := by
        rw [← heUa, ← heUb]
        exact (U.orderEmbOfFin rfl).strictMono hxz
      exact (S ∪ T).orderEmbOfFin rfl |>.lt_iff_lt.mp hlt
    rw [restrictTuple_apply, restrictTuple_apply, heUa, heUb]
    exact hs (hus a.2) (hus b.2) hab
  have h1 : s₁.card ≤ restrictedTupleLIS y S :=
    hbound S s₁ (Finset.filter_subset _ _) fun k hk ↦ (Finset.mem_filter.mp hk).2
  have h2 : s₂.card ≤ restrictedTupleLIS y T := by
    refine hbound T s₂ (Finset.filter_subset _ _) fun k hk ↦ ?_
    have hk' := Finset.mem_filter.mp hk
    have hmem : (S ∪ T).orderEmbOfFin rfl k ∈ S ∪ T := Finset.orderEmbOfFin_mem (S ∪ T) rfl k
    exact (Finset.mem_union.mp hmem).resolve_left hk'.2
  exact Nat.add_le_add h1 h2

/-- Subadditivity of `restrictedTupleLIS` over finite indexed unions. -/
theorem restrictedTupleLIS_biUnion_le {n : ℕ} {ι : Type*} (y : Fin n → ℝ)
    (I : Finset ι) (B : ι → Finset (Fin n)) :
    restrictedTupleLIS y (I.biUnion B) ≤ ∑ k ∈ I, restrictedTupleLIS y (B k) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, Finset.sum_empty, restrictedTupleLIS_def]
    exact seqLIS_le_card _
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (restrictedTupleLIS_union_le y (B a) (s.biUnion B)).trans (Nat.add_le_add_left ih _)

/-- Subadditivity of `seqLIS` over a finite cover of `Fin n`. -/
theorem seqLIS_le_sum_restrictedTupleLIS {n : ℕ} {ι : Type*} (y : Fin n → ℝ)
    (I : Finset ι) (B : ι → Finset (Fin n)) (hcov : ∀ i : Fin n, ∃ k ∈ I, i ∈ B k) :
    seqLIS y ≤ ∑ k ∈ I, restrictedTupleLIS y (B k) := by
  classical
  have huniv : Finset.univ = I.biUnion B := by
    ext i
    simp [hcov i]
  have htop : seqLIS y ≤ restrictedTupleLIS y Finset.univ := by
    obtain ⟨s, hs, hsc⟩ := exists_card_eq_seqLIS y
    rw [← hsc, restrictedTupleLIS_def]
    have hinj : Function.Injective
        (fun i : Fin n ↦ (Finset.univ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_univ i⟩) := by
      intro a b hab
      have := (Finset.univ.orderIsoOfFin rfl).symm.injective hab
      exact congrArg Subtype.val this
    rw [← Finset.card_image_of_injective s hinj]
    refine card_le_seqLIS fun x hx z hz hxz ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
    have heval : ∀ i : Fin n, (Finset.univ.orderEmbOfFin rfl)
        ((Finset.univ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_univ i⟩) = i := fun i ↦ by
      change ((Finset.univ.orderIsoOfFin rfl)
        ((Finset.univ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_univ i⟩) : Fin n) = i
      rw [OrderIso.apply_symm_apply]
    have hab : a < b := by
      have := (Finset.univ.orderEmbOfFin rfl).strictMono hxz
      rwa [heval a, heval b] at this
    rw [restrictTuple_apply, restrictTuple_apply, heval a, heval b]
    exact hs ha hb hab
  exact htop.trans (huniv ▸ restrictedTupleLIS_biUnion_le y I B)

/-- Superadditivity of `seqLIS` across ordered blocks whose indices and values are strictly
increasing across blocks. -/
theorem sum_restrictedTupleLIS_le_seqLIS {n : ℕ} {ι : Type*} [LinearOrder ι]
    (y : Fin n → ℝ) (I : Finset ι) (B : ι → Finset (Fin n))
    (hidx : ∀ k ∈ I, ∀ k' ∈ I, k < k' → ∀ i ∈ B k, ∀ j ∈ B k', i < j)
    (hval : ∀ k ∈ I, ∀ k' ∈ I, k < k' → ∀ i ∈ B k, ∀ j ∈ B k', y i < y j) :
    ∑ k ∈ I, restrictedTupleLIS y (B k) ≤ seqLIS y := by
  classical
  have hex : ∀ k : ι, ∃ s : Finset (Fin n),
      s ⊆ B k ∧ StrictMonoOn y (s : Set (Fin n)) ∧ s.card = restrictedTupleLIS y (B k) := by
    intro k
    obtain ⟨t, ht, htc⟩ := exists_card_eq_seqLIS (restrictTuple y (B k))
    let e := (B k).orderEmbOfFin rfl
    refine ⟨t.image e, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, -, rfl⟩
      exact Finset.orderEmbOfFin_mem (B k) rfl a
    · intro x hx z hz hxz
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
      exact ht ha hb (e.lt_iff_lt.mp hxz)
    · rw [Finset.card_image_of_injective t e.injective, htc, restrictedTupleLIS_def]
  choose S hSsub hSmono hScard using hex
  have hdisj : (I : Set ι).PairwiseDisjoint S := by
    intro k hk k' hk' hne
    change Disjoint (S k) (S k')
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hidx k hk k' hk' hlt i (hSsub k hi1) i (hSsub k' hi2)).false
    · exact (hidx k' hk' k hk hlt i (hSsub k' hi2) i (hSsub k hi1)).false
  calc
    ∑ k ∈ I, restrictedTupleLIS y (B k)
      = ∑ k ∈ I, (S k).card := Finset.sum_congr rfl fun k _ ↦ (hScard k).symm
    _ = (I.biUnion S).card := (Finset.card_biUnion hdisj).symm
    _ ≤ seqLIS y := by
      refine card_le_seqLIS fun a ha b hb hab ↦ ?_
      rcases Finset.mem_biUnion.mp ha with ⟨k, hk, hak⟩
      rcases Finset.mem_biUnion.mp hb with ⟨k', hk', hbk'⟩
      rcases lt_trichotomy k k' with hlt | rfl | hgt
      · exact hval k hk k' hk' hlt a (hSsub k hak) b (hSsub k' hbk')
      · exact hSmono k hak hbk' hab
      · exact absurd (hidx k' hk' k hk hgt b (hSsub k' hbk') a (hSsub k hak))
          (not_lt_of_gt hab)

/-! ### The Luce Distribution on `Equiv.Perm (Fin n)` -/

/-- The Luce probability weight assigned to a permutation $\sigma \in \mathfrak{S}_n$ for a
weight vector $\theta : \mathrm{Fin}\, n \to \mathbb{R}$:
$$\prod_{k=0}^{n-1} \frac{\theta(\sigma^{-1}(k))}{\sum_{j \ge k} \theta(\sigma^{-1}(j))}.$$ -/
noncomputable def luceWeight {n : ℕ} (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ k : Fin n, θ (σ⁻¹ k) / ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j), θ (σ⁻¹ j)

lemma luceWeight_def {n : ℕ} (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    luceWeight θ σ =
      ∏ k : Fin n, θ (σ⁻¹ k) / ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j), θ (σ⁻¹ j) := by
  rfl

theorem luceWeight_pos {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 < θ i) (σ : Equiv.Perm (Fin n)) :
    0 < luceWeight θ σ := by
  rw [luceWeight_def]
  refine Finset.prod_pos fun k _ ↦ div_pos (hθ _) ?_
  exact Finset.sum_pos (fun j _ ↦ hθ _) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩

theorem luceWeight_nonneg {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 < θ i) (σ : Equiv.Perm (Fin n)) :
    0 ≤ luceWeight θ σ :=
  (luceWeight_pos hθ σ).le

theorem luceWeight_smul {n : ℕ} {θ : Fin n → ℝ} {α : ℝ} (hα : 0 < α) (σ : Equiv.Perm (Fin n)) :
    luceWeight (fun i ↦ α * θ i) σ = luceWeight θ σ := by
  simp only [luceWeight_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hα.ne']

/-- The sum of `luceWeight θ σ` over all $\sigma \in \mathfrak{S}_n$ equals $1$ whenever all
weights are positive. -/
theorem sum_luceWeight_eq_one :
    ∀ {n : ℕ} {θ : Fin n → ℝ}, (∀ i, 0 < θ i) → ∑ σ : Equiv.Perm (Fin n), luceWeight θ σ = 1
  | 0, θ, _ => by
    simp [luceWeight_def]
  | n + 1, θ, hθ => by
    classical
    have htot_pos : 0 < ∑ i : Fin (n + 1), θ i :=
      Finset.sum_pos (fun i _ ↦ hθ i) Finset.univ_nonempty
    let fiber : Fin (n + 1) → Finset (Equiv.Perm (Fin (n + 1))) := fun a ↦
      Finset.univ.filter (fun σ ↦ σ⁻¹ 0 = a)
    have hpart : ∑ σ : Equiv.Perm (Fin (n + 1)), luceWeight θ σ =
        ∑ a : Fin (n + 1), ∑ σ ∈ fiber a, luceWeight θ σ := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext σ
        simp [fiber]
      · intro a _ b _ hab
        change Disjoint (fiber a) (fiber b)
        rw [Finset.disjoint_left]
        intro σ h1 h2
        exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    have hfiber_sum : ∀ a : Fin (n + 1),
        ∑ σ ∈ fiber a, luceWeight θ σ = θ a / ∑ i : Fin (n + 1), θ i := by
      intro a
      let e : Fin n → Fin (n + 1) := fun j ↦ Equiv.swap 0 a j.succ
      let θ' : Fin n → ℝ := fun j ↦ θ (e j)
      have hθ' : ∀ j, 0 < θ' j := fun j ↦ hθ (e j)
      let emb : Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + 1)) := fun τ ↦
        (Equiv.Perm.decomposeFin.symm (a, τ⁻¹))⁻¹
      have hemb_inv_zero : ∀ τ, (emb τ)⁻¹ 0 = a := fun τ ↦ by
        simp [emb, Equiv.Perm.decomposeFin_symm_apply_zero]
      have hemb_inv_succ : ∀ τ (k : Fin n), (emb τ)⁻¹ k.succ = e (τ⁻¹ k) := fun τ k ↦ by
        simp [emb, e, Equiv.Perm.decomposeFin_symm_apply_succ]
      have hemb_mem : ∀ τ, emb τ ∈ fiber a := fun τ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb_inv_zero τ⟩
      have hemb_inj : Function.Injective emb := by
        intro τ₁ τ₂ h
        have h1 : Equiv.Perm.decomposeFin.symm (a, τ₁⁻¹) =
            Equiv.Perm.decomposeFin.symm (a, τ₂⁻¹) := inv_injective h
        have h2 := Equiv.Perm.decomposeFin.symm.injective h1
        exact inv_injective (Prod.mk.inj h2).2
      have hemb_surj : ∀ σ ∈ fiber a, ∃ τ : Equiv.Perm (Fin n), emb τ = σ := by
        intro σ hσ
        have h0 : σ⁻¹ 0 = a := (Finset.mem_filter.mp hσ).2
        refine ⟨(Equiv.Perm.decomposeFin σ⁻¹).2⁻¹, ?_⟩
        simp only [emb, inv_inv]
        have hpair : (a, (Equiv.Perm.decomposeFin σ⁻¹).2) = Equiv.Perm.decomposeFin σ⁻¹ :=
          Prod.ext (by simp [Equiv.Perm.decomposeFin, h0]) rfl
        rw [hpair, Equiv.symm_apply_apply, inv_inv]
      have hwt : ∀ τ : Equiv.Perm (Fin n),
          luceWeight θ (emb τ) = (θ a / ∑ i : Fin (n + 1), θ i) * luceWeight θ' τ := by
        intro τ
        rw [luceWeight_def, Fin.prod_univ_succ, hemb_inv_zero]
        have h0sum : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ (0 : Fin (n + 1)) ≤ j),
            θ ((emb τ)⁻¹ j) = ∑ i : Fin (n + 1), θ i := by
          have hfilt : Finset.univ.filter (fun j : Fin (n + 1) ↦ (0 : Fin (n + 1)) ≤ j) =
              Finset.univ := by ext j; simp
          rw [hfilt]
          exact Equiv.sum_comp (emb τ)⁻¹ θ
        rw [h0sum]
        congr 1
        rw [luceWeight_def]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [hemb_inv_succ]
        congr 1
        have hsum_eq :
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k.succ ≤ j), θ ((emb τ)⁻¹ j) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j), θ' (τ⁻¹ j) := by
          symm
          refine Finset.sum_nbij Fin.succ ?_ ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Fin.succ_le_succ_iff.mpr (Finset.mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ h; exact Fin.succ_injective _ h
          · intro j hj
            have hle : k.succ ≤ j := (Finset.mem_filter.mp hj).2
            have hne : j ≠ 0 := ne_of_gt (lt_of_lt_of_le (Fin.succ_pos k) hle)
            refine ⟨j.pred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.succ_pred j hne⟩
            rw [← Fin.succ_le_succ_iff, Fin.succ_pred j hne]
            exact hle
          · intro j _
            rw [hemb_inv_succ]
        exact hsum_eq
      have hfin : ∑ σ ∈ fiber a, luceWeight θ σ =
          ∑ τ : Equiv.Perm (Fin n), luceWeight θ (emb τ) := by
        symm
        refine Finset.sum_nbij emb (fun τ _ ↦ hemb_mem τ) (fun _ _ _ _ h ↦ hemb_inj h)
          (fun σ hσ ↦ by obtain ⟨τ, rfl⟩ := hemb_surj σ hσ; exact ⟨τ, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hfin]
      simp_rw [hwt]
      rw [← Finset.mul_sum, sum_luceWeight_eq_one hθ', mul_one]
    simp_rw [hfiber_sum]
    rw [← Finset.sum_div, div_self htot_pos.ne']

/-- The Luce distribution $\mathrm{Luce}(\theta_1, \dots, \theta_n)$ as a measure on
`Equiv.Perm (Fin n)` equipped with the discrete (`⊤`) measurable space. -/
noncomputable def luceMeasure {n : ℕ} (θ : Fin n → ℝ) :
    @Measure (Equiv.Perm (Fin n)) ⊤ :=
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  Measure.sum fun σ : Equiv.Perm (Fin n) ↦ ENNReal.ofReal (luceWeight θ σ) • Measure.dirac σ

lemma luceMeasure_def {n : ℕ} (θ : Fin n → ℝ) :
    luceMeasure θ =
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      Measure.sum fun σ : Equiv.Perm (Fin n) ↦
        ENNReal.ofReal (luceWeight θ σ) • Measure.dirac σ := by rfl

theorem luceMeasure_singleton {n : ℕ} (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    @DFunLike.coe (@Measure (Equiv.Perm (Fin n)) ⊤) _ _ _ (luceMeasure θ) {σ} =
      ENNReal.ofReal (luceWeight θ σ) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  rw [luceMeasure_def, Measure.sum_apply _ (measurableSet_singleton σ), tsum_fintype]
  rw [Finset.sum_eq_single σ]
  · simp [Measure.dirac_apply']
  · intro τ _ hne
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton σ),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), mul_zero]
  · intro h; exact absurd (Finset.mem_univ σ) h

theorem isProbabilityMeasure_luceMeasure {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 < θ i) :
    @IsProbabilityMeasure (Equiv.Perm (Fin n)) ⊤ (luceMeasure θ) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  refine ⟨?_⟩
  rw [luceMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ luceWeight_nonneg hθ σ),
    sum_luceWeight_eq_one hθ, ENNReal.ofReal_one]

theorem luceMeasure_real_singleton {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 < θ i)
    (σ : Equiv.Perm (Fin n)) :
    @Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure θ) {σ} = luceWeight θ σ := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  rw [Measure.real, luceMeasure_singleton, ENNReal.toReal_ofReal (luceWeight_nonneg hθ σ)]

theorem luceMeasure_smul {n : ℕ} {θ : Fin n → ℝ} {α : ℝ} (hα : 0 < α) :
    luceMeasure (fun i ↦ α * θ i) = luceMeasure θ := by
  simp only [luceMeasure_def, luceWeight_smul hα]

theorem integral_luceMeasure {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 < θ i)
    (g : Equiv.Perm (Fin n) → ℝ) :
    (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      ∫ σ, g σ ∂(luceMeasure θ)) =
      ∑ σ : Equiv.Perm (Fin n), luceWeight θ σ * g σ := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  have hprob : IsProbabilityMeasure (luceMeasure θ) := isProbabilityMeasure_luceMeasure hθ
  have hfin : IsFiniteMeasure (Measure.sum fun σ : Equiv.Perm (Fin n) ↦
      ENNReal.ofReal (luceWeight θ σ) • Measure.dirac σ) := by
    rw [← luceMeasure_def]; infer_instance
  rw [luceMeasure_def, integral_sum_measure]
  · rw [tsum_fintype]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (luceWeight_nonneg hθ σ),
      smul_eq_mul]
  · exact Integrable.of_finite

/-- Expected LIS under $\mathrm{Luce}(\theta)$. -/
noncomputable def luceExpectedLIS {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  ∫ σ, (σ.lis : ℝ) ∂(luceMeasure θ)

lemma luceExpectedLIS_def {n : ℕ} (θ : Fin n → ℝ) :
    luceExpectedLIS θ =
      (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
        ∫ σ, (σ.lis : ℝ) ∂(luceMeasure θ)) := by rfl

theorem luceExpectedLIS_eq_sum {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 < θ i) :
    luceExpectedLIS θ = ∑ σ : Equiv.Perm (Fin n), luceWeight θ σ * (σ.lis : ℝ) :=
  integral_luceMeasure hθ (fun σ ↦ (σ.lis : ℝ))

/-! ### Stochastic Dominance, Asymptotics, and Convergence in Probability -/

/-- Real random variable $X$ on $(\Omega_1, P)$ stochastically dominates $Y$ on $(\Omega_2, Q)$:
$P(X \ge t) \ge Q(Y \ge t)$ for every $t \in \mathbb{R}$. -/
@[expose]
def StochDom {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P : Measure Ω₁) (X : Ω₁ → ℝ) (Q : Measure Ω₂) (Y : Ω₂ → ℝ) : Prop :=
  ∀ t : ℝ, Q.real {ω | t ≤ Y ω} ≤ P.real {ω | t ≤ X ω}

lemma stochDom_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P : Measure Ω₁) (X : Ω₁ → ℝ) (Q : Measure Ω₂) (Y : Ω₂ → ℝ) :
    StochDom P X Q Y ↔ ∀ t : ℝ, Q.real {ω | t ≤ Y ω} ≤ P.real {ω | t ≤ X ω} := Iff.rfl

theorem StochDom.of_le_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (h : ∀ᵐ ω ∂P, Y ω ≤ X ω) :
    StochDom P X P Y := by
  intro t
  rw [Measure.real, Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [h] with ω hω ht
  exact ht.trans hω

theorem StochDom.trans {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω₃] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P₃ : Measure Ω₃}
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} {X₃ : Ω₃ → ℝ}
    (h12 : StochDom P₁ X₁ P₂ X₂) (h23 : StochDom P₂ X₂ P₃ X₃) :
    StochDom P₁ X₁ P₃ X₃ :=
  fun t ↦ (h23 t).trans (h12 t)

private lemma integral_nat_eq_sum_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℕ} (hZ : Measurable Z)
    {N : ℕ} (hZN : ∀ ω, Z ω ≤ N) :
    ∫ ω, (Z ω : ℝ) ∂μ = ∑ k ∈ Finset.Icc 1 N, μ.real {ω | (k : ℝ) ≤ (Z ω : ℝ)} := by
  have hpt : ∀ ω, (Z ω : ℝ) = ∑ k ∈ Finset.Icc 1 N,
      Set.indicator {ω' | (k : ℝ) ≤ (Z ω' : ℝ)} (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    have hZle : Z ω ≤ N := hZN ω
    have hcard : ((Finset.Icc 1 N).filter (fun k ↦ k ≤ Z ω)).card = Z ω := by
      have heq : (Finset.Icc 1 N).filter (fun k ↦ k ≤ Z ω) = Finset.Icc 1 (Z ω) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [heq, Nat.card_Icc]; omega
    calc
      (Z ω : ℝ) = (((Finset.Icc 1 N).filter (fun k ↦ k ≤ Z ω)).card : ℝ) := by rw [hcard]
      _ = ∑ k ∈ Finset.Icc 1 N, if k ≤ Z ω then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      _ = ∑ k ∈ Finset.Icc 1 N,
          Set.indicator {ω' | (k : ℝ) ≤ (Z ω' : ℝ)} (fun _ ↦ (1 : ℝ)) ω := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k ≤ Z ω
        · have hmem : ω ∈ {ω' | (k : ℝ) ≤ (Z ω' : ℝ)} := by
            simpa only [Set.mem_ofPred_eq, Nat.cast_le] using hk
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Set.indicator_of_mem hmem]
        · have hmem : ω ∉ {ω' | (k : ℝ) ≤ (Z ω' : ℝ)} := by
            simpa only [Set.mem_ofPred_eq, Nat.cast_le] using hk
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Set.indicator_of_notMem hmem]
  have hfun : (fun ω ↦ (Z ω : ℝ)) = fun ω ↦ ∑ k ∈ Finset.Icc 1 N,
      Set.indicator {ω' | (k : ℝ) ≤ (Z ω' : ℝ)} (fun _ ↦ (1 : ℝ)) ω := funext hpt
  rw [hfun]
  have hsum_ind : ∀ s : Finset ℕ,
      ∫ ω, (∑ k ∈ s, Set.indicator {ω' | (k : ℝ) ≤ (Z ω' : ℝ)} (fun _ ↦ (1 : ℝ)) ω) ∂μ =
        ∑ k ∈ s, μ.real {ω | (k : ℝ) ≤ (Z ω : ℝ)} := by
    intro s
    classical
    have hint_s : ∀ t : Finset ℕ, Integrable
        (fun ω ↦ ∑ k ∈ t, Set.indicator {ω' | (k : ℝ) ≤ (Z ω' : ℝ)} (fun _ ↦ (1 : ℝ)) ω) μ := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact ((integrable_const (1 : ℝ)).indicator
          (measurableSet_le measurable_const (measurable_from_top.comp hZ))).add iht
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hma : MeasurableSet {ω' | (a : ℝ) ≤ (Z ω' : ℝ)} :=
        measurableSet_le measurable_const (measurable_from_top.comp hZ)
      have hint_a : Integrable (Set.indicator {ω' | (a : ℝ) ≤ (Z ω' : ℝ)} (fun _ ↦ (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator hma
      rw [integral_add hint_a (hint_s s), integral_indicator_const (1 : ℝ) hma,
        smul_eq_mul, mul_one, ih]
  exact hsum_ind (Finset.Icc 1 N)

/-- For nonnegative discrete integer-valued random variables (bounded by `N`), stochastic dominance
implies the expectation inequality. -/
theorem StochDom.integral_nat_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {Q : Measure Ω₂} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω₁ → ℕ} {Y : Ω₂ → ℕ} (hX : Measurable X) (hY : Measurable Y)
    {N : ℕ} (hXN : ∀ ω, X ω ≤ N) (hYN : ∀ ω, Y ω ≤ N)
    (hdom : StochDom P (fun ω ↦ (X ω : ℝ)) Q (fun ω ↦ (Y ω : ℝ))) :
    ∫ ω, (Y ω : ℝ) ∂Q ≤ ∫ ω, (X ω : ℝ) ∂P := by
  rw [integral_nat_eq_sum_tail Q hY hYN, integral_nat_eq_sum_tail P hX hXN]
  exact Finset.sum_le_sum fun k _ ↦ hdom k

/-- Two-sided multiplicative comparability $a_\alpha \asymp b_\alpha$ uniformly over an index type
$\iota$ (with a uniform constant $C > 0$). -/
@[expose]
def AsympEq {ι : Type*} (a b : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i : ι, C⁻¹ * b i ≤ a i ∧ a i ≤ C * b i

lemma asympEq_def {ι : Type*} (a b : ι → ℝ) :
    AsympEq a b ↔ ∃ C : ℝ, 0 < C ∧ ∀ i : ι, C⁻¹ * b i ≤ a i ∧ a i ≤ C * b i := Iff.rfl

theorem AsympEq.symm {ι : Type*} {a b : ι → ℝ} (h : AsympEq a b) : AsympEq b a := by
  obtain ⟨C, hC, hle⟩ := h
  refine ⟨C, hC, fun i ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hle i
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hC.le)
    rwa [inv_mul_cancel_left₀ hC.ne'] at this
  · have := mul_le_mul_of_nonneg_left h1 hC.le
    rwa [mul_inv_cancel_left₀ hC.ne'] at this

theorem AsympEq.trans {ι : Type*} {a b c : ι → ℝ} (hab : AsympEq a b) (hbc : AsympEq b c) :
    AsympEq a c := by
  obtain ⟨C₁, hC₁, h1⟩ := hab
  obtain ⟨C₂, hC₂, h2⟩ := hbc
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun i ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · calc
      (C₁ * C₂)⁻¹ * c i = C₁⁻¹ * (C₂⁻¹ * c i) := by rw [mul_inv]; ring
      _ ≤ C₁⁻¹ * b i := mul_le_mul_of_nonneg_left (h2 i).1 (inv_nonneg.mpr hC₁.le)
      _ ≤ a i := (h1 i).1
  · calc
      a i ≤ C₁ * b i := (h1 i).2
      _ ≤ C₁ * (C₂ * c i) := mul_le_mul_of_nonneg_left (h2 i).2 hC₁.le
      _ = (C₁ * C₂) * c i := (mul_assoc _ _ _).symm

/-- Order-of-magnitude equivalence in probability $A_n \asymp_{\mathbb{P}} B_n$ as in
Section 1.4 of the paper: $\lim_{\varepsilon \to 0^+} \liminf_{n \to \infty}
\mathbb{P}(A_n / B_n \in [\varepsilon, 1/\varepsilon]) = 1$. -/
@[expose]
def AsympInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (A : ∀ n, Ω n → ℝ) (B : ℕ → ℝ) : Prop :=
  Tendsto (fun ε : ℝ ↦ liminf (fun n : ℕ ↦
      (P n).real {ω | ε ≤ A n ω / B n ∧ A n ω / B n ≤ ε⁻¹}) atTop)
    (𝓝[>] (0 : ℝ)) (𝓝 1)

/-- $\limsup_{n\to\infty} X_n \le x$ in probability: for every $\delta > 0$,
$P_n(X_n \ge x + \delta) \to 0$. -/
@[expose]
def LimsupInProbLe {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (x : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ (P n).real {ω | x + δ ≤ X n ω}) atTop (𝓝 0)

/-- $\liminf_{n\to\infty} X_n \ge x$ in probability: for every $\delta > 0$,
$P_n(X_n \le x - \delta) \to 0$. -/
@[expose]
def LiminfInProbGe {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (x : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ (P n).real {ω | X n ω ≤ x - δ}) atTop (𝓝 0)

/-- Convergence in probability $X_n \to x$ along a sequence of probability spaces:
for every $\delta > 0$, $P_n(|X_n - x| \ge \delta) \to 0$. -/
@[expose]
def TendstoInProbConst {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (x : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ (P n).real {ω | δ ≤ |X n ω - x|}) atTop (𝓝 0)

theorem tendstoInProbConst_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ} {x : ℝ} :
    TendstoInProbConst P X x ↔ LimsupInProbLe P X x ∧ LiminfInProbGe P X x := by
  constructor
  · intro h
    refine ⟨fun δ hδ ↦ ?_, fun δ hδ ↦ ?_⟩
    · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
        (h δ hδ)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact (le_abs_self _).trans' (by linarith)
    · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
        (h δ hδ)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact (neg_le_abs _).trans' (by linarith)
  · rintro ⟨hup, hlo⟩ δ hδ
    have hsub : ∀ n, {ω | δ ≤ |X n ω - x|} ⊆ {ω | x + δ ≤ X n ω} ∪ {ω | X n ω ≤ x - δ} := by
      intro n ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rcases le_abs.mp hω with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hsum : Tendsto (fun n ↦ (P n).real {ω | x + δ ≤ X n ω} +
        (P n).real {ω | X n ω ≤ x - δ}) atTop (𝓝 0) := by
      simpa using (hup δ hδ).add (hlo δ hδ)
    exact squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ (measureReal_mono (hsub n)).trans (measureReal_union_le _ _)) hsum

/-! ### Weight Buckets, Canonical Weights, and $\psi_f(n)$ -/

/-- Logarithmic weight bucket $B_k^{(n)} = \{i \in \mathrm{Fin}\, n : k \le -\log \theta_i < k+1\}$
for $k \in \mathbb{Z}$. -/
noncomputable def weightBucket {n : ℕ} (θ : Fin n → ℝ) (k : ℤ) : Finset (Fin n) :=
  by classical
  exact Finset.univ.filter fun i ↦ (k : ℝ) ≤ -Real.log (θ i) ∧ -Real.log (θ i) < (k : ℝ) + 1

/-- Bucket size $m_k^{(n)} = \# B_k^{(n)}$. -/
noncomputable def bucketCard {n : ℕ} (θ : Fin n → ℝ) (k : ℤ) : ℕ :=
  (weightBucket θ k).card

lemma mem_weightBucket_iff {n : ℕ} {θ : Fin n → ℝ} {k : ℤ} {i : Fin n} :
    i ∈ weightBucket θ k ↔ (k : ℝ) ≤ -Real.log (θ i) ∧ -Real.log (θ i) < (k : ℝ) + 1 := by
  classical
  simp [weightBucket]

lemma bucketCard_def {n : ℕ} (θ : Fin n → ℝ) (k : ℤ) :
    bucketCard θ k = (weightBucket θ k).card := by rfl

/-- The finite set of integers $k$ for which `weightBucket θ k` is nonempty (specifically, the
image of `i ↦ ⌊-Real.log (θ i)⌋`). -/
noncomputable def activeBuckets {n : ℕ} (θ : Fin n → ℝ) : Finset ℤ :=
  Finset.univ.image fun i : Fin n ↦ ⌊-Real.log (θ i)⌋

lemma activeBuckets_def {n : ℕ} (θ : Fin n → ℝ) :
    activeBuckets θ = Finset.univ.image fun i : Fin n ↦ ⌊-Real.log (θ i)⌋ := by rfl

theorem mem_weightBucket_iff_floor {n : ℕ} {θ : Fin n → ℝ} {k : ℤ} {i : Fin n} :
    i ∈ weightBucket θ k ↔ ⌊-Real.log (θ i)⌋ = k := by
  rw [mem_weightBucket_iff, Int.floor_eq_iff]

theorem bucketCard_eq_zero_of_notMem_activeBuckets {n : ℕ} {θ : Fin n → ℝ} {k : ℤ}
    (hk : k ∉ activeBuckets θ) :
    bucketCard θ k = 0 := by
  rw [bucketCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  apply hk
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (mem_weightBucket_iff_floor.mp hi)⟩

/-- The growth-rate sum $\sum_{k \in \mathbb{Z}} \sqrt{m_k^{(n)}}$ from Theorem 2.1. -/
noncomputable def growthSum {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  ∑' k : ℤ, Real.sqrt (bucketCard θ k : ℝ)

theorem growthSum_eq_sum_activeBuckets {n : ℕ} (θ : Fin n → ℝ) :
    growthSum θ = ∑ k ∈ activeBuckets θ, Real.sqrt (bucketCard θ k : ℝ) := by
  rw [growthSum, tsum_eq_sum]
  intro k hk
  rw [bucketCard_eq_zero_of_notMem_activeBuckets hk, Nat.cast_zero, Real.sqrt_zero]

theorem growthSum_nonneg {n : ℕ} (θ : Fin n → ℝ) : 0 ≤ growthSum θ := by
  rw [growthSum_eq_sum_activeBuckets]
  exact Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

theorem sum_bucketCard_eq {n : ℕ} (θ : Fin n → ℝ) :
    ∑ k ∈ activeBuckets θ, bucketCard θ k = n := by
  classical
  have hpart : ∀ k ∈ activeBuckets θ,
      weightBucket θ k = Finset.univ.filter (fun i : Fin n ↦ ⌊-Real.log (θ i)⌋ = k) := by
    intro k _
    ext i
    simp [mem_weightBucket_iff_floor]
  calc
    ∑ k ∈ activeBuckets θ, bucketCard θ k
      = ∑ k ∈ activeBuckets θ, (Finset.univ.filter (fun i : Fin n ↦ ⌊-Real.log (θ i)⌋ = k)).card :=
        Finset.sum_congr rfl fun k hk ↦ by rw [bucketCard_def, hpart k hk]
    _ = (Finset.univ : Finset (Fin n)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext i
        simp [activeBuckets]
      · intro a _ b _ hab
        change Disjoint (Finset.univ.filter (fun i : Fin n ↦ ⌊-Real.log (θ i)⌋ = a))
          (Finset.univ.filter (fun i : Fin n ↦ ⌊-Real.log (θ i)⌋ = b))
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    _ = n := Finset.card_fin n

theorem sqrt_le_growthSum {n : ℕ} (θ : Fin n → ℝ) :
    Real.sqrt (n : ℝ) ≤ growthSum θ := by
  rw [growthSum_eq_sum_activeBuckets]
  have hsq : (n : ℝ) ≤ (∑ k ∈ activeBuckets θ, Real.sqrt (bucketCard θ k : ℝ)) ^ 2 := by
    calc
      (n : ℝ) = ∑ k ∈ activeBuckets θ, (bucketCard θ k : ℝ) := by
        exact_mod_cast (sum_bucketCard_eq θ).symm
      _ = ∑ k ∈ activeBuckets θ, (Real.sqrt (bucketCard θ k : ℝ)) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ (Real.sq_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ (∑ k ∈ activeBuckets θ, Real.sqrt (bucketCard θ k : ℝ)) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _, hsq⟩

/-- Canonically associated weights $\theta_i^{(n)}(f) = f((i - 1) / n)$ for $1 \le i \le n$,
indexed by $i \in \mathrm{Fin}\, n$ as $f(i / n)$. -/
noncomputable def canonicalWeights (f : ℝ → ℝ) (n : ℕ) : Fin n → ℝ :=
  fun i ↦ f ((i : ℝ) / (n : ℝ))

@[simp]
lemma canonicalWeights_apply (f : ℝ → ℝ) (n : ℕ) (i : Fin n) :
    canonicalWeights f n i = f ((i : ℝ) / (n : ℝ)) := by rfl

/-- Level set $A_k = \{x \in (0, 1) : k \le -\log f(x) < k + 1\}$ from Proposition 2.4. -/
noncomputable def levelSet (f : ℝ → ℝ) (k : ℕ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | (k : ℝ) ≤ -Real.log (f x) ∧ -Real.log (f x) < (k : ℝ) + 1}

lemma mem_levelSet_iff {f : ℝ → ℝ} {k : ℕ} {x : ℝ} :
    x ∈ levelSet f k ↔ x ∈ Ioo (0 : ℝ) 1 ∧ (k : ℝ) ≤ -Real.log (f x) ∧
      -Real.log (f x) < (k : ℝ) + 1 := Iff.rfl

/-- Level-set Lebesgue measure $p_k = \mathrm{Leb}(A_k)$. -/
noncomputable def levelMeasure (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  volume.real (levelSet f k)

lemma levelMeasure_def (f : ℝ → ℝ) (k : ℕ) :
    levelMeasure f k = volume.real (levelSet f k) := by rfl

theorem levelMeasure_nonneg (f : ℝ → ℝ) (k : ℕ) : 0 ≤ levelMeasure f k :=
  measureReal_nonneg

/-- The growth-rate proxy $\psi_f(n) = \sum_{k=0}^\infty \min\{n p_k, \sqrt{n p_k}\}$ from
Proposition 2.4. -/
noncomputable def psiFn (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, min ((n : ℝ) * levelMeasure f k) (Real.sqrt ((n : ℝ) * levelMeasure f k))

lemma psiFn_def (f : ℝ → ℝ) (n : ℕ) :
    psiFn f n =
      ∑' k : ℕ, min ((n : ℝ) * levelMeasure f k) (Real.sqrt ((n : ℝ) * levelMeasure f k)) := by rfl

/-! ### The Luce Permuton $\mu_f$, Its Density $\rho_f$, and Variational Functional -/

/-- The cumulative distribution function $F(x) = 1 - \int_0^1 e^{-x f(t)}\, dt$ on $[0, \infty)$
from Theorem 1.4 (`eq: function F`). -/
noncomputable def luceCdf (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - ∫ t in (0 : ℝ)..1, Real.exp (-x * f t)

lemma luceCdf_def (f : ℝ → ℝ) (x : ℝ) :
    luceCdf f x = 1 - ∫ t in (0 : ℝ)..1, Real.exp (-x * f t) := by rfl

@[simp]
lemma luceCdf_zero (f : ℝ → ℝ) : luceCdf f 0 = 0 := by
  simp [luceCdf_def]

/-- The inverse $F^{-1}(y) = \inf \{x \ge 0 : y \le F(x)\}$ of `luceCdf f` on $[0, 1)$. -/
noncomputable def luceCdfInv (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ y ≤ luceCdf f x}

lemma luceCdfInv_def (f : ℝ → ℝ) (y : ℝ) :
    luceCdfInv f y = sInf {x : ℝ | 0 ≤ x ∧ y ≤ luceCdf f x} := by rfl

/-- The density
$\rho_f(x, y) = \frac{f(x) e^{-f(x) F^{-1}(y)}}{\int_0^1 f(t) e^{-f(t) F^{-1}(y)}\, dt}$
of the Luce permuton $\mu_f$ from Theorem 1.4 (`eq: density of the Luce permuton`). -/
noncomputable def luceDensity (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (f p.1 * Real.exp (-f p.1 * luceCdfInv f p.2)) /
    ∫ t in (0 : ℝ)..1, f t * Real.exp (-f t * luceCdfInv f p.2)

lemma luceDensity_def (f : ℝ → ℝ) (p : ℝ × ℝ) :
    luceDensity f p =
      (f p.1 * Real.exp (-f p.1 * luceCdfInv f p.2)) /
        ∫ t in (0 : ℝ)..1, f t * Real.exp (-f t * luceCdfInv f p.2) := by rfl

/-- The Luce permuton measure $\mu_f$ on $\mathbb{R}^2$: the law of $(U, F(E / f(U)))$ where
$U \sim \mathrm{Unif}([0, 1])$ and $E \sim \mathrm{Exp}(1)$ are independent. -/
noncomputable def lucePermutonMeasure (f : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (unitUniformMeasure.prod (expMeasure 1)).map
    fun p : ℝ × ℝ ↦ (p.1, luceCdf f (p.2 / f p.1))

lemma lucePermutonMeasure_def (f : ℝ → ℝ) :
    lucePermutonMeasure f =
      (unitUniformMeasure.prod (expMeasure 1)).map
        fun p : ℝ × ℝ ↦ (p.1, luceCdf f (p.2 / f p.1)) := by rfl

/-- Right-continuous non-decreasing curve $\phi : [0, a) \to [0, b)$ used in the variational
problems of Proposition 3.12, Theorem 3.13, and Lemma 3.14. -/
def IsRightContMonoCurve (a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  MonotoneOn φ (Ico 0 a) ∧
    (∀ t ∈ Ico 0 a, φ t ∈ Ico 0 b) ∧
    (∀ t ∈ Ico 0 a, ContinuousWithinAt φ (Ici t) t)

lemma isRightContMonoCurve_iff (a b : ℝ) (φ : ℝ → ℝ) :
    IsRightContMonoCurve a b φ ↔
      MonotoneOn φ (Ico 0 a) ∧
        (∀ t ∈ Ico 0 a, φ t ∈ Ico 0 b) ∧
        (∀ t ∈ Ico 0 a, ContinuousWithinAt φ (Ici t) t) := Iff.rfl

/-- Right-continuous non-decreasing curve $u : [0, 1) \to [0, \infty)$ used in Lemma 3.14. -/
def IsRightContNonnegCurve (u : ℝ → ℝ) : Prop :=
  MonotoneOn u (Ico 0 1) ∧
    (∀ t ∈ Ico 0 1, 0 ≤ u t) ∧
    (∀ t ∈ Ico 0 1, ContinuousWithinAt u (Ici t) t)

lemma isRightContNonnegCurve_iff (u : ℝ → ℝ) :
    IsRightContNonnegCurve u ↔
      MonotoneOn u (Ico 0 1) ∧
        (∀ t ∈ Ico 0 1, 0 ≤ u t) ∧
        (∀ t ∈ Ico 0 1, ContinuousWithinAt u (Ici t) t) := Iff.rfl

/-- The variational integral $\int_0^a \sqrt{\phi'(t) \rho(t, \phi(t))}\, dt$. -/
noncomputable def variationalIntegral (ρ : ℝ × ℝ → ℝ) (a : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..a, Real.sqrt (deriv φ t * ρ (t, φ t))

lemma variationalIntegral_def (ρ : ℝ × ℝ → ℝ) (a : ℝ) (φ : ℝ → ℝ) :
    variationalIntegral ρ a φ = ∫ t in (0 : ℝ)..a, Real.sqrt (deriv φ t * ρ (t, φ t)) := by rfl

/-- The extended-nonnegative variational supremum
$\sup_{\phi \in \mathcal{C}^\nearrow(a, b)} \int_0^a \sqrt{\phi'(t) \rho(t, \phi(t))}\, dt$
in $\mathbb{R}_{\ge 0}^\infty$ (guarding the case where the supremum may be $+\infty$). -/
noncomputable def variationalConstENN (ρ : ℝ × ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ (φ : ℝ → ℝ) (_ : IsRightContMonoCurve a b φ),
    ∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (Real.sqrt (deriv φ t * ρ (t, φ t)))

lemma variationalConstENN_def (ρ : ℝ × ℝ → ℝ) (a b : ℝ) :
    variationalConstENN ρ a b =
      ⨆ (φ : ℝ → ℝ) (_ : IsRightContMonoCurve a b φ),
        ∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (Real.sqrt (deriv φ t * ρ (t, φ t))) := by rfl

/-- Real-valued variational constant $K(f) = \sup_{\phi : [0,1) \nearrow [0,1)}
\int_0^1 \sqrt{\phi'(t) \rho_f(t, \phi(t))}\, dt$ from Theorem 3.13. -/
noncomputable def variationalConst (f : ℝ → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ φ : ℝ → ℝ, IsRightContMonoCurve 1 1 φ ∧
    v = variationalIntegral (luceDensity f) 1 φ}

lemma variationalConst_def (f : ℝ → ℝ) :
    variationalConst f =
      sSup {v : ℝ | ∃ φ : ℝ → ℝ, IsRightContMonoCurve 1 1 φ ∧
        v = variationalIntegral (luceDensity f) 1 φ} := by rfl

/-- The reformulated variational functional $A(u) = \int_0^1 \sqrt{f(t) u'(t) e^{-f(t) u(t)}}\, dt$
from Lemma 3.14 and Section 3.4. -/
noncomputable def variationalScoreU (f : ℝ → ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (f t * deriv u t * Real.exp (-f t * u t))

lemma variationalScoreU_def (f : ℝ → ℝ) (u : ℝ → ℝ) :
    variationalScoreU f u =
      ∫ t in (0 : ℝ)..1, Real.sqrt (f t * deriv u t * Real.exp (-f t * u t)) := by rfl

end Papers.arxiv_2610_30382

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.HubRefined
public import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Tactic.Linarith

/-!
# Canonical Joint Spectral Radius and Digraph SCC Bridge (`arXiv:2609.30817v2`)

Connects the paper's `SpectralAtMostOne` and `CycleHubProperty` conditions to the canonical
`Matrix.jointSpectralRadius` (`PaperLib.LinearAlgebra.Matrix.JointSpectralRadius`) and
`Digraph` / `Digraph.SCC` / `Digraph.IsAcyclic` APIs (`PaperLib.Combinatorics.Digraph`):

* `realMatrixSet B` embeds a nonnegative integer matrix family `B : α → Matrix Q Q ℕ` into
  `Set (Matrix Q Q ℝ)`.
* `jointSpectralRadius_realMatrixSet_le_one_iff` proves unconditionally for any `[Finite α]` and
  `[Fintype Q] [DecidableEq Q]` (including empty `Q` and empty `α`) that
  `Matrix.jointSpectralRadius (realMatrixSet B) ≤ 1 ↔ SpectralAtMostOne B`.
* `supportDigraph B` realizes the directed support graph on `Q` and characterizes `Hub.Reach`,
  `Hub.SameComponent`, and `Hub.CycleHubProperty` in terms of `Relation.ReflTransGen`,
  `Digraph.toSCC`, and `Digraph.IsAcyclic` on vertex-deleted SCCs.
* `mortality_quadratic_jsr`, `mortality_finset_quadratic`,
  `mortality_finset_finite_monoid_quadratic`, and `spectral_componentwise_jsr` deliver the
  canonical `4n^2 - 3n` and componentwise mortality upper bounds.

## Main declarations

* `Papers.arxiv_2609_30817.Hub.realMatrixSet`,
  `Papers.arxiv_2609_30817.Hub.realMatrixSet_def`,
  `Papers.arxiv_2609_30817.Hub.mem_realMatrixSet_iff`,
  `Papers.arxiv_2609_30817.Hub.wordMatrix_eq_list_prod`,
  `Papers.arxiv_2609_30817.Hub.wordMatrix_map_cast`,
  `Papers.arxiv_2609_30817.Hub.jointSpectralRadius_realMatrixSet_le_one_iff`
* `Papers.arxiv_2609_30817.Hub.supportDigraph`,
  `Papers.arxiv_2609_30817.Hub.supportDigraph_def`,
  `Papers.arxiv_2609_30817.Hub.supportDigraph_adj`,
  `Papers.arxiv_2609_30817.Hub.reach_iff_reflTransGen_supportDigraph`,
  `Papers.arxiv_2609_30817.Hub.sameComponent_iff_toSCC_eq`,
  `Papers.arxiv_2609_30817.Hub.cycleHubProperty_iff_scc_isAcyclic`
* `Papers.arxiv_2609_30817.Hub.mortality_quadratic_jsr`,
  `Papers.arxiv_2609_30817.Hub.mortality_finset_quadratic`,
  `Papers.arxiv_2609_30817.Hub.mortality_finset_finite_monoid_quadratic`,
  `Papers.arxiv_2609_30817.Hub.spectral_componentwise_jsr`

## Source correspondence

* `code-bounds-proof.tex` (Section 1 & Section 4,
  , `\eqref{eq:mortality-bound}`, and `\eqref{eq:componentwise}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817.Hub

open scoped BigOperators Topology Matrix.Norms.Operator
open Filter PrefixExtraction

section JSRBridge

/-- Image of a nonnegative integer matrix family `B` in `Matrix Q Q ℝ` via `Nat.cast`. -/
def realMatrixSet {α Q : Type*} (B : α → Matrix Q Q ℕ) : Set (Matrix Q Q ℝ) :=
  Set.range fun a ↦ (B a).map (Nat.cast : ℕ → ℝ)

/-- Definitional unfolding of `realMatrixSet`. -/
theorem realMatrixSet_def {α Q : Type*} (B : α → Matrix Q Q ℕ) :
    realMatrixSet B = Set.range fun a ↦ (B a).map (Nat.cast : ℕ → ℝ) := rfl

/-- Membership characterization for `realMatrixSet B`. -/
@[simp] theorem mem_realMatrixSet_iff {α Q : Type*} (B : α → Matrix Q Q ℕ)
    (A : Matrix Q Q ℝ) :
    A ∈ realMatrixSet B ↔ ∃ a, (B a).map (Nat.cast : ℕ → ℝ) = A := Iff.rfl

/-- `wordMatrix B w` coincides with the list product `(w.map B).prod`. -/
theorem wordMatrix_eq_list_prod {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (B : α → Matrix Q Q ℕ) (w : List α) :
    wordMatrix B w = (w.map B).prod := by
  induction w with
  | nil => simp [wordMatrix_nil]
  | cons a w ih => simp [wordMatrix_cons, ih]

/-- Casting `wordMatrix B w` to `ℝ` distributes as a product of matrices in `realMatrixSet B`. -/
theorem wordMatrix_map_cast {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (B : α → Matrix Q Q ℕ) (w : List α) :
    (wordMatrix B w).map (Nat.cast : ℕ → ℝ) =
      (w.map fun a ↦ (B a).map (Nat.cast : ℕ → ℝ)).prod := by
  induction w with
  | nil =>
    ext i j
    by_cases h : i = j <;> simp [wordMatrix_nil, h]
  | cons a w ih =>
    rw [wordMatrix_cons, List.map_cons, List.prod_cons, ← ih]
    ext i j
    simp [Matrix.mul_apply]

private lemma entry_le_entryL1Norm_wordMatrix {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (B : α → Matrix Q Q ℕ) (w : List α) (p q : Q) :
    (wordMatrix B w p q : ℝ) ≤ ((wordMatrix B w).map (Nat.cast : ℕ → ℝ)).entryL1Norm := by
  have hnn : ∀ i j, 0 ≤ ((wordMatrix B w).map (Nat.cast : ℕ → ℝ)) i j := fun i j ↦
    Nat.cast_nonneg _
  rw [Matrix.entryL1Norm_eq_sum_of_nonneg hnn]
  have hinner : (wordMatrix B w p q : ℝ) ≤ ∑ j : Q, (wordMatrix B w p j : ℝ) :=
    Finset.single_le_sum (f := fun j ↦ (wordMatrix B w p j : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ q)
  have houter : (∑ j : Q, (wordMatrix B w p j : ℝ)) ≤
      ∑ i : Q, ∑ j : Q, (wordMatrix B w i j : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ ∑ j : Q, (wordMatrix B w i j : ℝ))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ p)
  exact hinner.trans houter

private lemma tendsto_const_rpow_inv_nat_real {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ c ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
  simpa [Function.comp_def] using
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp tendsto_inv_atTop_nhds_zero_nat

/-- Equivalence between `Matrix.jointSpectralRadius (realMatrixSet B) ≤ 1` and
`SpectralAtMostOne B` for any finite family of nonnegative integer matrices. -/
theorem jointSpectralRadius_realMatrixSet_le_one_iff {α Q : Type*}
    [Fintype Q] [DecidableEq Q] [Finite α] (B : α → Matrix Q Q ℕ) :
    Matrix.jointSpectralRadius (realMatrixSet B) ≤ 1 ↔ SpectralAtMostOne B := by
  by_cases hQ : IsEmpty Q
  · constructor
    · intro _ c _
      refine ⟨0, le_rfl, fun _ p _ ↦ isEmptyElim p⟩
    · intro _
      rw [Matrix.jointSpectralRadius_of_isEmpty]
      norm_num
  let _ : Nonempty Q := not_isEmpty_iff.mp hQ
  by_cases hα : IsEmpty α
  · have hempty : realMatrixSet B = ∅ := by
      ext A
      simp only [mem_realMatrixSet_iff, Set.mem_empty_iff_false, iff_false, not_exists]
      intro a
      exact isEmptyElim a
    constructor
    · intro _ c _
      refine ⟨1, zero_le_one, fun w p q ↦ ?_⟩
      cases w with
      | nil =>
        simp only [wordMatrix_nil, List.length_nil, pow_zero, mul_one]
        by_cases hpq : p = q <;> simp [Matrix.one_apply, hpq]
      | cons a _ => exact isEmptyElim a
    · intro _
      rw [hempty, Matrix.jointSpectralRadius_empty]
      norm_num
  let _ : Nonempty α := not_isEmpty_iff.mp hα
  have hSne : (realMatrixSet B).Nonempty := ⟨_, ⟨Classical.arbitrary α, rfl⟩⟩
  have hSbd : Bornology.IsBounded (realMatrixSet B) := (Set.finite_range _).isBounded
  constructor
  · intro hjsr c hc
    have ht := Matrix.tendsto_jointSpectralRadius_entryL1Norm (realMatrixSet B)
    have hev : ∀ᶠ k : ℕ in atTop,
        Matrix.jointProductEntryL1Sup (realMatrixSet B) k ^ (k : ℝ)⁻¹ < c :=
      ht.eventually (gt_mem_nhds (hjsr.trans_lt hc))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let M : ℕ := max N 1
    let S₀ : Finset ℕ := Finset.range (M + 1)
    have hS₀ne : S₀.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
    let K : ℝ := max 1 (S₀.sup' hS₀ne (Matrix.jointProductEntryL1Sup (realMatrixSet B)))
    have hKge : 1 ≤ K := le_max_left _ _
    have hKnn : 0 ≤ K := zero_le_one.trans hKge
    refine ⟨K, hKnn, fun w p q ↦ ?_⟩
    by_cases hlen : w.length ≤ M
    · by_cases hw : w.length = 0
      · have hnil : w = [] := List.length_eq_zero_iff.mp hw
        subst hnil
        have hone : (wordMatrix B [] p q : ℝ) ≤ 1 := by
          by_cases hpq : p = q <;> simp [wordMatrix_nil, hpq]
        simpa using hone.trans hKge
      · have hpos : 0 < w.length := Nat.pos_of_ne_zero hw
        let f : Fin w.length → Matrix Q Q ℝ := fun r ↦ (B (w[r.val])).map (Nat.cast : ℕ → ℝ)
        have hf : ∀ r, f r ∈ realMatrixSet B := fun r ↦ ⟨w[r.val], rfl⟩
        have hprod : (List.ofFn f).prod = (wordMatrix B w).map (Nat.cast : ℕ → ℝ) := by
          rw [wordMatrix_map_cast]
          congr 1
          refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
          simp [f]
        have hsup : ((wordMatrix B w).map (Nat.cast : ℕ → ℝ)).entryL1Norm ≤
            Matrix.jointProductEntryL1Sup (realMatrixSet B) w.length := by
          rw [← hprod]
          exact Matrix.entryL1Norm_list_prod_le_jointProductEntryL1Sup hSbd hpos hf
        have hmem : w.length ∈ S₀ := Finset.mem_range.mpr (Nat.lt_succ_of_le hlen)
        have hKbound : Matrix.jointProductEntryL1Sup (realMatrixSet B) w.length ≤ K :=
          (Finset.le_sup' (Matrix.jointProductEntryL1Sup (realMatrixSet B)) hmem).trans
            (le_max_right _ _)
        have hpowc : 1 ≤ c ^ w.length := one_le_pow₀ hc.le
        calc
          (wordMatrix B w p q : ℝ) ≤ ((wordMatrix B w).map (Nat.cast : ℕ → ℝ)).entryL1Norm :=
            entry_le_entryL1Norm_wordMatrix B w p q
          _ ≤ K := hsup.trans hKbound
          _ ≤ K * c ^ w.length := le_mul_of_one_le_right hKnn hpowc
    · have hgt : M < w.length := Nat.lt_of_not_ge hlen
      have hgeN : N ≤ w.length := (le_max_left N 1).trans hgt.le
      have hpos : 0 < w.length := by omega
      have hltc : Matrix.jointProductEntryL1Sup (realMatrixSet B) w.length ^
          (w.length : ℝ)⁻¹ < c := hN w.length hgeN
      have hnonneg : 0 ≤ Matrix.jointProductEntryL1Sup (realMatrixSet B) w.length :=
        Matrix.jointProductEntryL1Sup_nonneg _ _
      have hrpow : Matrix.jointProductEntryL1Sup (realMatrixSet B) w.length ≤ c ^ w.length := by
        have hpow' : (Matrix.jointProductEntryL1Sup (realMatrixSet B) w.length ^
            (w.length : ℝ)⁻¹) ^ w.length ≤ c ^ w.length :=
          pow_le_pow_left₀ (Real.rpow_nonneg hnonneg _) hltc.le w.length
        have hid : (Matrix.jointProductEntryL1Sup (realMatrixSet B) w.length ^
            (w.length : ℝ)⁻¹) ^ w.length =
            Matrix.jointProductEntryL1Sup (realMatrixSet B) w.length := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), Real.rpow_one]
        rwa [hid] at hpow'
      let f : Fin w.length → Matrix Q Q ℝ := fun r ↦ (B (w[r.val])).map (Nat.cast : ℕ → ℝ)
      have hf : ∀ r, f r ∈ realMatrixSet B := fun r ↦ ⟨w[r.val], rfl⟩
      have hprod : (List.ofFn f).prod = (wordMatrix B w).map (Nat.cast : ℕ → ℝ) := by
        rw [wordMatrix_map_cast]
        congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
        simp [f]
      have hsup : ((wordMatrix B w).map (Nat.cast : ℕ → ℝ)).entryL1Norm ≤
          Matrix.jointProductEntryL1Sup (realMatrixSet B) w.length := by
        rw [← hprod]
        exact Matrix.entryL1Norm_list_prod_le_jointProductEntryL1Sup hSbd hpos hf
      calc
        (wordMatrix B w p q : ℝ) ≤ ((wordMatrix B w).map (Nat.cast : ℕ → ℝ)).entryL1Norm :=
          entry_le_entryL1Norm_wordMatrix B w p q
        _ ≤ c ^ w.length := hsup.trans hrpow
        _ ≤ K * c ^ w.length := le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hc.le) _)
          hKge
  · intro hspec
    rw [SpectralAtMostOne_def] at hspec
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    obtain ⟨K, _, hbound⟩ := hspec c hc
    let C : ℝ := (Fintype.card Q : ℝ) ^ 2 * K + 1
    have hCpos : 0 < C := by positivity
    have hsup_le : ∀ k : ℕ, 0 < k →
        Matrix.jointProductEntryL1Sup (realMatrixSet B) k ≤ C * c ^ k := by
      intro k _
      rw [Matrix.jointProductEntryL1Sup_def]
      let A₀ : Matrix Q Q ℝ := (B (Classical.arbitrary α)).map (Nat.cast : ℕ → ℝ)
      refine csSup_le ⟨(List.ofFn fun _ : Fin k ↦ A₀).prod.entryL1Norm,
        inferInstance, hSne, hSbd, fun _ ↦ A₀, fun _ ↦ ⟨_, rfl⟩, rfl⟩ ?_
      rintro _ ⟨_, _, _, f, hf, rfl⟩
      choose a ha using fun r ↦ (mem_realMatrixSet_iff B (f r)).mp (hf r)
      let w : List α := List.ofFn a
      have hprod : (List.ofFn f).prod = (wordMatrix B w).map (Nat.cast : ℕ → ℝ) := by
        rw [wordMatrix_map_cast]
        congr 1
        refine List.ext_getElem (by simp [w]) fun i hi1 hi2 ↦ ?_
        simp [w, ha]
      rw [hprod, Matrix.entryL1Norm_eq_sum_of_nonneg (M := (wordMatrix B w).map (Nat.cast : ℕ → ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _)]
      have hwlen : w.length = k := by simp [w]
      have hsum : (∑ p : Q, ∑ q : Q, (wordMatrix B w p q : ℝ)) ≤
          ∑ _p : Q, ∑ _q : Q, K * c ^ k := by
        refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
        simpa [hwlen] using hbound w p q
      have hcard : (∑ _p : Q, ∑ _q : Q, K * c ^ k) = (Fintype.card Q : ℝ) ^ 2 * K * c ^ k := by
        simp [sq, mul_assoc]
      have hC : (Fintype.card Q : ℝ) ^ 2 * K * c ^ k ≤ C * c ^ k := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hc.le) _)
        dsimp only [C]
        linarith
      exact hsum.trans (hcard.le.trans hC)
    have hrpow_le : ∀ᶠ k : ℕ in atTop,
        Matrix.jointProductEntryL1Sup (realMatrixSet B) k ^ (k : ℝ)⁻¹ ≤
          C ^ (k : ℝ)⁻¹ * c := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hnn := Matrix.jointProductEntryL1Sup_nonneg (realMatrixSet B) k
      have hc0 : 0 ≤ c := zero_le_one.trans hc.le
      calc
        Matrix.jointProductEntryL1Sup (realMatrixSet B) k ^ (k : ℝ)⁻¹
            ≤ (C * c ^ k) ^ (k : ℝ)⁻¹ :=
          Real.rpow_le_rpow hnn (hsup_le k hk) (by positivity)
        _ = C ^ (k : ℝ)⁻¹ * (c ^ k) ^ (k : ℝ)⁻¹ :=
          Real.mul_rpow hCpos.le (pow_nonneg hc0 k)
        _ = C ^ (k : ℝ)⁻¹ * c := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc0,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
    have hlimL := Matrix.tendsto_jointSpectralRadius_entryL1Norm (realMatrixSet B)
    have hlimR : Tendsto (fun k : ℕ ↦ C ^ (k : ℝ)⁻¹ * c) atTop (𝓝 c) := by
      simpa using (tendsto_const_rpow_inv_nat_real hCpos).mul tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlimL hlimR hrpow_le

end JSRBridge

section SupportDigraphBridge

/-- Directed support graph of a nonnegative matrix family `B`: an arc `(p, q)` exists iff
`0 < B a p q` for some generator `a : α`. -/
def supportDigraph {α Q : Type*} (B : α → Matrix Q Q ℕ) : Digraph Q where
  Adj p q := ∃ a, 0 < B a p q

/-- Definitional unfolding of `supportDigraph`. -/
theorem supportDigraph_def {α Q : Type*} (B : α → Matrix Q Q ℕ) :
    supportDigraph B = ⟨fun p q ↦ ∃ a, 0 < B a p q⟩ := rfl

/-- Adjacency characterization for `supportDigraph B`. -/
@[simp] theorem supportDigraph_adj {α Q : Type*} (B : α → Matrix Q Q ℕ) (p q : Q) :
    (supportDigraph B).Adj p q ↔ ∃ a, 0 < B a p q := Iff.rfl

/-- `Hub.Reach B p q` coincides with reflexive-transitive reachability in `supportDigraph B`. -/
theorem reach_iff_reflTransGen_supportDigraph {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (B : α → Matrix Q Q ℕ) (p q : Q) :
    Reach B p q ↔ Relation.ReflTransGen (supportDigraph B).Adj p q := by
  constructor
  · rintro ⟨w, hw⟩
    induction w generalizing p with
    | nil =>
      have hpq : p = q := by
        by_contra hne
        simp [wordMatrix_nil, hne] at hw
      subst hpq
      exact Relation.ReflTransGen.refl
    | cons a w ih =>
      obtain ⟨s, hs, hsq⟩ := positive_split B [a] w p q hw
      have hadj : (supportDigraph B).Adj p s :=
        ⟨a, by simpa [wordMatrix_cons, wordMatrix_nil] using hs⟩
      exact Relation.ReflTransGen.head hadj (ih s hsq)
  · intro h
    induction h with
    | refl => exact reach_refl B p
    | tail _ hadj ih =>
      obtain ⟨a, ha⟩ := hadj
      exact reach_trans ih ⟨[a], by simpa [wordMatrix_cons, wordMatrix_nil] using ha⟩

/-- `Hub.SameComponent B p q` coincides with equality of strongly connected components in
`supportDigraph B`. -/
theorem sameComponent_iff_toSCC_eq {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (B : α → Matrix Q Q ℕ) (p q : Q) :
    SameComponent B p q ↔ (supportDigraph B).toSCC p = (supportDigraph B).toSCC q := by
  rw [SameComponent_def, Digraph.toSCC_eq_iff,
    reach_iff_reflTransGen_supportDigraph, reach_iff_reflTransGen_supportDigraph]

/-- `Hub.CycleHubProperty B` holds iff every strongly connected component `C` of
`supportDigraph B` contains a hub vertex `q ∈ C.carrier` whose deletion leaves
`(supportDigraph B).induce (C.carrier \ {q})` acyclic. -/
theorem cycleHubProperty_iff_scc_isAcyclic {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (B : α → Matrix Q Q ℕ) :
    CycleHubProperty B ↔
      ∀ C : (supportDigraph B).SCC,
        ∃ q ∈ C.carrier, ((supportDigraph B).induce (C.carrier \ {q})).IsAcyclic := by
  rw [CycleHubProperty_def]
  constructor
  · intro hcycle C
    obtain ⟨p, rfl⟩ := (supportDigraph B).toSCC_surjective C
    obtain ⟨q, hsame, hacyc⟩ := hcycle p
    have hqmem : q ∈ ((supportDigraph B).toSCC p).carrier := by
      rw [Digraph.SCC.mem_carrier]
      exact ((sameComponent_iff_toSCC_eq B p q).mp hsame).symm
    refine ⟨q, hqmem, ?_⟩
    rw [Digraph.isAcyclic_iff]
    intro u hu
    apply hacyc u.1
    have hlift : ∀ x y : (((supportDigraph B).toSCC p).carrier \ {q} : Set Q),
        Relation.TransGen
          ((supportDigraph B).induce (((supportDigraph B).toSCC p).carrier \ {q})).Adj x y →
        Relation.TransGen (ComponentAvoidEdge B p q) x.1 y.1 := by
      intro x y hxy
      induction hxy with
      | @single b hedge =>
        refine Relation.TransGen.single ?_
        rw [ComponentAvoidEdge_def, AvoidEdge_def]
        have hx : SameComponent B p x.1 :=
          (sameComponent_iff_toSCC_eq B p x.1).mpr (by simpa using x.2.1.symm)
        have hb : SameComponent B p b.1 :=
          (sameComponent_iff_toSCC_eq B p b.1).mpr (by simpa using b.2.1.symm)
        exact ⟨hx, hb, x.2.2, b.2.2, Digraph.induce_adj.mp hedge⟩
      | @tail z w' _ hedge ih =>
        refine ih.tail ?_
        rw [ComponentAvoidEdge_def, AvoidEdge_def]
        have hz : SameComponent B p z.1 :=
          (sameComponent_iff_toSCC_eq B p z.1).mpr (by simpa using z.2.1.symm)
        have hw' : SameComponent B p w'.1 :=
          (sameComponent_iff_toSCC_eq B p w'.1).mpr (by simpa using w'.2.1.symm)
        exact ⟨hz, hw', z.2.2, w'.2.2, Digraph.induce_adj.mp hedge⟩
    exact hlift u u hu
  · intro hscc p
    obtain ⟨q, hqmem, hacyc⟩ := hscc ((supportDigraph B).toSCC p)
    have hsame : SameComponent B p q :=
      (sameComponent_iff_toSCC_eq B p q).mpr (Digraph.SCC.mem_carrier.mp hqmem).symm
    refine ⟨q, hsame, fun u hu ↦ ?_⟩
    have hlift : ∀ x y : Q, Relation.TransGen (ComponentAvoidEdge B p q) x y →
        ∃ (hx : x ∈ ((supportDigraph B).toSCC p).carrier \ {q})
          (hy : y ∈ ((supportDigraph B).toSCC p).carrier \ {q}),
          Relation.TransGen
            ((supportDigraph B).induce (((supportDigraph B).toSCC p).carrier \ {q})).Adj
            ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hxy
      induction hxy with
      | @single b hedge =>
        rw [ComponentAvoidEdge_def, AvoidEdge_def] at hedge
        have hx : x ∈ ((supportDigraph B).toSCC p).carrier \ {q} :=
          ⟨(sameComponent_iff_toSCC_eq B p x).mp hedge.1 |>.symm, hedge.2.2.1⟩
        have hb : b ∈ ((supportDigraph B).toSCC p).carrier \ {q} :=
          ⟨(sameComponent_iff_toSCC_eq B p b).mp hedge.2.1 |>.symm, hedge.2.2.2.1⟩
        exact ⟨hx, hb, Relation.TransGen.single (Digraph.induce_adj.mpr hedge.2.2.2.2)⟩
      | @tail z w' _ hedge ih =>
        obtain ⟨hx, hz, ht⟩ := ih
        rw [ComponentAvoidEdge_def, AvoidEdge_def] at hedge
        have hw' : w' ∈ ((supportDigraph B).toSCC p).carrier \ {q} :=
          ⟨(sameComponent_iff_toSCC_eq B p w').mp hedge.2.1 |>.symm, hedge.2.2.2.1⟩
        exact ⟨hx, hw', ht.tail (Digraph.induce_adj.mpr hedge.2.2.2.2)⟩
    obtain ⟨hu1, _, htr⟩ := hlift u u hu
    exact (Digraph.isAcyclic_iff.mp hacyc) ⟨u, hu1⟩ htr

end SupportDigraphBridge

section CanonicalMortality

/-- Canonical `4n^2 - 3n` mortality upper bound phrased directly in terms of
`PaperLib`'s `Matrix.jointSpectralRadius` and `Digraph.SCC` / `Digraph.IsAcyclic`. -/
theorem mortality_quadratic_jsr {α Q : Type*} [Fintype Q] [DecidableEq Q]
    [Finite α] [Nonempty α] (B : α → Matrix Q Q ℕ)
    (hcycle : ∀ C : (supportDigraph B).SCC,
      ∃ q ∈ C.carrier, ((supportDigraph B).induce (C.carrier \ {q})).IsAcyclic)
    (hjsr : Matrix.jointSpectralRadius (realMatrixSet B) ≤ 1)
    (hmortal : ∃ z : List α, wordMatrix B z = 0) :
    ∃ w : List α, w.length ≤ 4 * (Fintype.card Q) ^ 2 - 3 * Fintype.card Q ∧
      wordMatrix B w = 0 :=
  spectral_graph_quadratic B ((cycleHubProperty_iff_scc_isAcyclic B).mpr hcycle)
    ((jointSpectralRadius_realMatrixSet_le_one_iff B).mp hjsr) hmortal

private lemma lift_mem_list {γ : Type*} {M : Finset γ} (zs : List γ)
    (hz : zs.Forall (· ∈ M)) :
    ∃ z : List {x // x ∈ M}, z.map Subtype.val = zs := by
  induction zs with
  | nil => exact ⟨[], rfl⟩
  | cons A zs ih =>
    simp only [List.forall_cons] at hz
    obtain ⟨z, hz'⟩ := ih hz.2
    exact ⟨⟨A, hz.1⟩ :: z, by simp [hz']⟩

/-- Canonical `4n^2 - 3n` mortality upper bound for any nonempty finite set `M` of
`n × n` (`n ≥ 1`) nonnegative integer matrices. -/
theorem mortality_finset_quadratic {n : ℕ} (M : Finset (Matrix (Fin n) (Fin n) ℕ))
    (hM : M.Nonempty) (hn : 1 ≤ n)
    (hcycle : ∀ C : (supportDigraph (fun a : {A // A ∈ M} ↦ a.1)).SCC,
      ∃ q ∈ C.carrier,
        ((supportDigraph (fun a : {A // A ∈ M} ↦ a.1)).induce (C.carrier \ {q})).IsAcyclic)
    (hjsr : Matrix.jointSpectralRadius (realMatrixSet (fun a : {A // A ∈ M} ↦ a.1)) ≤ 1)
    (hmortal : ∃ zs : List (Matrix (Fin n) (Fin n) ℕ),
      zs.Forall (· ∈ M) ∧ zs.prod = 0) :
    ∃ ms : List (Matrix (Fin n) (Fin n) ℕ),
      ms.Forall (· ∈ M) ∧ 0 < ms.length ∧ ms.length ≤ 4 * n ^ 2 - 3 * n ∧ ms.prod = 0 := by
  let B : {A // A ∈ M} → Matrix (Fin n) (Fin n) ℕ := fun a ↦ a.1
  let _ : Nonempty {A // A ∈ M} := ⟨⟨hM.choose, hM.choose_spec⟩⟩
  obtain ⟨zs, hzs, hzprod⟩ := hmortal
  obtain ⟨z, hzmap⟩ := lift_mem_list zs hzs
  have hzm : wordMatrix B z = 0 := by
    rw [wordMatrix_eq_list_prod]
    simpa [B, hzmap] using hzprod
  obtain ⟨w, hwlen, hwzero⟩ := mortality_quadratic_jsr B hcycle hjsr ⟨z, hzm⟩
  let ms := w.map (fun a : {A // A ∈ M} ↦ a.1)
  have hms_mem : ms.Forall (· ∈ M) := List.forall_iff_forall_mem.mpr fun X hX ↦ by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hX
    exact a.2
  have hms_prod : ms.prod = 0 := by
    rw [wordMatrix_eq_list_prod] at hwzero
    exact hwzero
  have hms_pos : 0 < ms.length := by
    by_contra h0
    have hnil : ms = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    have hprod1 : ms.prod = 1 := by rw [hnil]; rfl
    rw [hms_prod] at hprod1
    have h01 := congrFun (congrFun hprod1 ⟨0, hn⟩) ⟨0, hn⟩
    simp at h01
  refine ⟨ms, hms_mem, hms_pos, ?_, hms_prod⟩
  simpa [ms, Fintype.card_fin] using hwlen

/-- Canonical `4n^2 - 3n` mortality upper bound for a finite `n × n` (`n ≥ 1`) nonnegative
integer matrix family generating a finite matrix monoid. -/
theorem mortality_finset_finite_monoid_quadratic {n : ℕ}
    (M : Finset (Matrix (Fin n) (Fin n) ℕ))
    (hM : M.Nonempty) (hn : 1 ≤ n)
    (hcycle : ∀ C : (supportDigraph (fun a : {A // A ∈ M} ↦ a.1)).SCC,
      ∃ q ∈ C.carrier,
        ((supportDigraph (fun a : {A // A ∈ M} ↦ a.1)).induce (C.carrier \ {q})).IsAcyclic)
    (hfinite : (Submonoid.closure (M : Set (Matrix (Fin n) (Fin n) ℕ)) :
      Set (Matrix (Fin n) (Fin n) ℕ)).Finite)
    (hmortal : ∃ zs : List (Matrix (Fin n) (Fin n) ℕ),
      zs.Forall (· ∈ M) ∧ zs.prod = 0) :
    ∃ ms : List (Matrix (Fin n) (Fin n) ℕ),
      ms.Forall (· ∈ M) ∧ 0 < ms.length ∧ ms.length ≤ 4 * n ^ 2 - 3 * n ∧ ms.prod = 0 := by
  let B : {A // A ∈ M} → Matrix (Fin n) (Fin n) ℕ := fun a ↦ a.1
  have hrange : (Set.range (wordMatrix B)).Finite := by
    refine hfinite.subset ?_
    rintro A ⟨w, rfl⟩
    rw [wordMatrix_eq_list_prod]
    exact Submonoid.list_prod_mem _ fun X hX ↦ by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hX
      exact Submonoid.subset_closure a.2
  have hjsr : Matrix.jointSpectralRadius (realMatrixSet B) ≤ 1 :=
    (jointSpectralRadius_realMatrixSet_le_one_iff B).mpr (finite_products_spectral B hrange)
  exact mortality_finset_quadratic M hM hn hcycle hjsr hmortal

/-- Componentwise mortality bound in terms of `Matrix.jointSpectralRadius` and
`supportDigraph` SCCs. -/
theorem spectral_componentwise_jsr {α Q : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] [Nonempty α] (B : α → Matrix Q Q ℕ)
    (hcycle : ∀ C : (supportDigraph B).SCC,
      ∃ q ∈ C.carrier, ((supportDigraph B).induce (C.carrier \ {q})).IsAcyclic)
    (hjsr : Matrix.jointSpectralRadius (realMatrixSet B) ≤ 1)
    (hmortal : ∃ z : List α, wordMatrix B z = 0) :
    ∃ D : OrderedHubDecomp Q, IsOrderedHubs B D ∧ ∃ w : List α,
      w.length ≤ ∑ i, quadratic (returnBound (restrict B D.component i) (D.hub i)) ∧
      wordMatrix B w = 0 :=
  spectral_componentwise B ((cycleHubProperty_iff_scc_isAcyclic B).mpr hcycle)
    ((jointSpectralRadius_realMatrixSet_le_one_iff B).mp hjsr) hmortal

end CanonicalMortality

end Papers.arxiv_2609_30817.Hub

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.BufferedPercolationMain
public import Papers.arxiv_2610_25391.SmallBlockEntropic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Buffered Entropic Factorization (`prop:buffered-entropic-factorization`)

Derives the deterministic and high-probability `G(n, d/n)` buffered entropic factorization
inequality and relaxation-time bound for the marginal single-site Glauber dynamics on `bufU G D`
(`prop:buffered-entropic-factorization`, `arXiv:2610.25391v2`, `section/rapid-mixing.tex`,
lines 549--617).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.buffered_entropic_factorization`
- `Papers.arxiv_2610_25391.buffered_entropic_factorization_rpow_le`
- `Papers.arxiv_2610_25391.buffered_entropic_factorization_high_prob`

## Source correspondence

`section/rapid-mixing.tex`, lines 549--617 (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Marginal Boundedness Preservation and Product Factorization Helpers -/

section ProductHelpers

private lemma extendPin_mem' {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (U : Finset V)
    (τ : (Uᶜ : Finset V) → Fin q) (σ : ↥U → Fin q) {v : V} (hv : v ∈ U) :
    extendPin U τ σ v = σ ⟨v, hv⟩ := by
  change (if h : v ∈ U then σ ⟨v, h⟩ else τ ⟨v, Finset.mem_compl.mpr h⟩) = σ ⟨v, hv⟩
  split_ifs; rfl

private lemma extendPin_notMem' {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (U : Finset V)
    (τ : (Uᶜ : Finset V) → Fin q) (σ : ↥U → Fin q) {v : V} (hv : v ∉ U) :
    extendPin U τ σ v = τ ⟨v, Finset.mem_compl.mpr hv⟩ := by
  change (if h : v ∈ U then σ ⟨v, h⟩ else τ ⟨v, Finset.mem_compl.mpr h⟩) =
    τ ⟨v, Finset.mem_compl.mpr hv⟩
  split_ifs; rfl

private lemma restrictDist_eq_marginal' {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (U : Finset V) (τ : (Uᶜ : Finset V) → Fin q) (σ : ↥U → Fin q) :
    restrictDist μ U τ σ = marginalSpinDist (condSpinDist μ Uᶜ τ) U σ := rfl

private lemma sum_marginalSpinDist_filter_eq' {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (W : Finset V) (P : (↥W → Fin q) → Prop) [DecidablePred P] :
    ∑ σ ∈ Finset.univ.filter P, marginalSpinDist μ W σ =
      ∑ x ∈ Finset.univ.filter (fun x : V → Fin q ↦ P (fun w : ↥W ↦ x w.1)), μ x := by
  classical
  have hν_eq : ∀ σ : ↥W → Fin q, marginalSpinDist μ W σ =
      ∑ x ∈ Finset.univ.filter (fun x : V → Fin q ↦ ∀ w : ↥W, x w.1 = σ w), μ x := by
    intro σ; rw [marginalSpinDist_def, pinMass_def]
  simp_rw [hν_eq]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun x : V → Fin q ↦ P (fun w : ↥W ↦ x w.1))
    (t := Finset.univ.filter P) (g := fun x (w : ↥W) ↦ x w.1)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩) μ
  refine Eq.trans (Finset.sum_congr rfl fun σ hσ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl) hfib
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
  exact ⟨fun h ↦ ⟨funext h ▸ (Finset.mem_filter.mp hσ).2, h⟩, (·.2)⟩

private def liftPin {V : Type*} (W : Finset V) {q : ℕ} (Λ : Finset ↥W) (τ : ↥Λ → Fin q) :
    ↥(Λ.map ⟨Subtype.val, Subtype.val_injective⟩) → Fin q := fun w ↦
  let hw : w.1 ∈ W := let ⟨u, _, hu⟩ := Finset.mem_map.mp w.2; hu ▸ u.2
  τ ⟨⟨w.1, hw⟩,
    let ⟨u, hu, hu'⟩ := Finset.mem_map.mp w.2
    (Subtype.ext hu'.symm : (⟨w.1, hw⟩ : ↥W) = u) ▸ hu⟩

private lemma liftPin_iff {V : Type*} {W : Finset V} {q : ℕ} (Λ : Finset ↥W) (τ : ↥Λ → Fin q)
    (x : V → Fin q) :
    (∀ u : ↥Λ, x u.1.1 = τ u) ↔
      (∀ w : ↥(Λ.map ⟨Subtype.val, Subtype.val_injective⟩), x w.1 = liftPin W Λ τ w) :=
  ⟨fun h w ↦ h ⟨⟨w.1, _⟩, _⟩, fun h u ↦
    (h ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩).trans
      (congrArg τ (Subtype.ext (Subtype.ext rfl)))⟩

private lemma isMarginallyBounded_marginalSpinDist {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {μ : (V → Fin q) → ℝ} {b : ℝ} (hmb : IsMarginallyBounded μ b) (W : Finset V) :
    IsMarginallyBounded (marginalSpinDist μ W) b := by
  classical
  let ν := marginalSpinDist μ W
  rw [isMarginallyBounded_def]
  intro Λ τ hτ v hv c
  let Λ' : Finset V := Λ.map ⟨Subtype.val, Subtype.val_injective⟩
  let τ' : ↥Λ' → Fin q := liftPin W Λ τ
  have hpin : pinMass ν Λ τ = pinMass μ Λ' τ' := by
    rw [pinMass_def, sum_marginalSpinDist_filter_eq', pinMass_def]
    exact Finset.sum_congr
      (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact liftPin_iff Λ τ x)
      fun _ _ ↦ rfl
  have hm_eq : singleSiteMarginal (condSpinDist ν Λ τ) v c =
      singleSiteMarginal (condSpinDist μ Λ' τ') v.1 c := by
    rw [singleSiteMarginal_def, singleSiteMarginal_def, Finset.sum_filter, Finset.sum_filter]
    have hL (σ : ↥W → Fin q) :
        (if σ v = c then condSpinDist ν Λ τ σ else 0) =
          (if σ v = c ∧ ∀ u : ↥Λ, σ u.1 = τ u then ν σ else 0) / pinMass μ Λ' τ' := by
      rw [condSpinDist_def]; dsimp only; rw [← hpin]
      by_cases h1 : σ v = c <;> by_cases h2 : ∀ u : ↥Λ, σ u.1 = τ u
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 h2, zero_div]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 h1, zero_div]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 h1, zero_div]
    have hR (x : V → Fin q) :
        (if x v.1 = c then condSpinDist μ Λ' τ' x else 0) =
          (if x v.1 = c ∧ ∀ w : ↥Λ', x w.1 = τ' w then μ x else 0) / pinMass μ Λ' τ' := by
      rw [condSpinDist_def]; dsimp only
      by_cases h1 : x v.1 = c <;> by_cases h2 : ∀ w : ↥Λ', x w.1 = τ' w
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 h2, zero_div]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 h1, zero_div]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 h1, zero_div]
    simp_rw [hL, hR, ← Finset.sum_div]; congr 1
    rw [← Finset.sum_filter (fun σ : ↥W → Fin q ↦ σ v = c ∧ ∀ u : ↥Λ, σ u.1 = τ u),
      ← Finset.sum_filter (fun x : V → Fin q ↦ x v.1 = c ∧ ∀ w : ↥Λ', x w.1 = τ' w),
      sum_marginalSpinDist_filter_eq']
    exact Finset.sum_congr (by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun _ ↦ liftPin_iff Λ τ x) fun _ _ ↦ rfl
  have hv' : v.1 ∉ Λ' := fun hm ↦
    let ⟨_, huΛ, hu⟩ := Finset.mem_map.mp hm
    hv (Subtype.ext hu ▸ huΛ)
  rw [hm_eq]
  exact ((isMarginallyBounded_def μ b).mp hmb) Λ' τ' (hpin ▸ hτ) v.1 hv' c

private lemma marginalSpinDist_of_prod {X : Type*} [Fintype X] [DecidableEq X] {q k : ℕ}
    (B : Fin k → Finset X) (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hcov : Finset.univ.biUnion B = Finset.univ)
    (νs : ∀ i : Fin k, (↥(B i) → Fin q) → ℝ) (hνs : ∀ i, IsProbDist (νs i))
    {ρ : (X → Fin q) → ℝ} (hρ : ∀ σ : X → Fin q, ρ σ = ∏ i : Fin k, νs i (fun u ↦ σ u.1))
    (i : Fin k) : marginalSpinDist ρ (B i) = νs i := by
  classical
  let iOf (x : X) : Fin k := Classical.choose (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ x))
  have hx_mem (x : X) : x ∈ B (iOf x) :=
    (Classical.choose_spec (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ x))).2
  have hiOf_eq {j : Fin k} {x : X} (hx : x ∈ B j) : iOf x = j := by
    by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (hx_mem x) hx
  have hi_eq (y : ∀ j : ↥(Finset.univ.erase i), ↥(B j.1) → Fin q) {j₁ j₂ : ↥(Finset.univ.erase i)}
      (h : j₁ = j₂) {x : X} (h1 : x ∈ B j₁.1) (h2 : x ∈ B j₂.1) :
      y j₁ ⟨x, h1⟩ = y j₂ ⟨x, h2⟩ := by subst h; rfl
  let J := (Finset.univ : Finset (Fin k)).erase i
  let gInv (s : ↥(B i) → Fin q) (y : ∀ j : ↥J, ↥(B j.1) → Fin q) : X → Fin q := fun x ↦
    if hx : x ∈ B i then s ⟨x, hx⟩
    else y ⟨iOf x, Finset.mem_erase.mpr ⟨fun h ↦ hx (h ▸ hx_mem x), Finset.mem_univ _⟩⟩
      ⟨x, hx_mem x⟩
  ext s
  rw [marginalSpinDist_def, pinMass_def]
  have hsum_bij :
      (∑ σ ∈ Finset.univ.filter (fun σ : X → Fin q ↦ ∀ u : ↥(B i), σ u.1 = s u), ρ σ) =
        ∑ y : (∀ j : ↥J, ↥(B j.1) → Fin q), νs i s * ∏ j : ↥J, νs j.1 (y j) := by
    refine Finset.sum_bij (fun σ _ j u ↦ σ u.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun σ₁ h₁ σ₂ h₂ heq ↦ funext fun x ↦ ?_) (fun y _ ↦ ⟨gInv s y, ?_, ?_⟩) (fun σ hσ ↦ ?_)
    · by_cases hx : x ∈ B i
      · exact ((Finset.mem_filter.mp h₁).2 ⟨x, hx⟩).trans
          ((Finset.mem_filter.mp h₂).2 ⟨x, hx⟩).symm
      · have hne : iOf x ≠ i := fun h ↦ hx (h ▸ hx_mem x)
        exact congrFun (congrFun heq ⟨iOf x, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩)
          ⟨x, hx_mem x⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u ↦ ?_⟩
      simp [gInv, u.2]
    · ext j u
      have hj : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
      have hu_not : u.1 ∉ B i := fun hu ↦ Finset.disjoint_left.mp (hdisj hj) u.2 hu
      simp only [gInv, hu_not, ↓reduceDIte]
      have hi1 : (⟨iOf u.1,
          Finset.mem_erase.mpr ⟨fun h ↦ hu_not (h ▸ hx_mem u.1), Finset.mem_univ _⟩⟩ : ↥J) = j :=
        Subtype.ext (hiOf_eq u.2)
      exact congrArg Fin.val (hi_eq y hi1 (hx_mem u.1) u.2)
    · rw [hρ σ, ← Finset.mul_prod_erase Finset.univ (fun j ↦ νs j (fun u ↦ σ u.1))
        (Finset.mem_univ i)]
      congr 1
      · exact congrArg (νs i) (funext fun u ↦ (Finset.mem_filter.mp hσ).2 u)
      · exact (Finset.prod_coe_sort J (fun j ↦ νs j (fun u ↦ σ u.1))).symm
  rw [hsum_bij, ← Finset.mul_sum, ← Fintype.prod_sum (fun (j : ↥J) z ↦ νs j.1 z),
    Finset.prod_eq_one (fun j _ ↦ (hνs j.1).sum_eq_one), mul_one]

private lemma restrictDist_of_prod {X : Type*} [Fintype X] [DecidableEq X] {q k : ℕ}
    (B : Fin k → Finset X) (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hcov : Finset.univ.biUnion B = Finset.univ)
    (νs : ∀ i : Fin k, (↥(B i) → Fin q) → ℝ) (hνs : ∀ i, IsProbDist (νs i))
    {ρ : (X → Fin q) → ℝ} (hρ : ∀ σ : X → Fin q, ρ σ = ∏ i : Fin k, νs i (fun u ↦ σ u.1))
    (i : Fin k) {τ : ((B i)ᶜ : Finset X) → Fin q} (hτ : 0 < pinMass ρ (B i)ᶜ τ) :
    restrictDist ρ (B i) τ = νs i := by
  classical
  let iOf (x : X) : Fin k := Classical.choose (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ x))
  have hx_mem (x : X) : x ∈ B (iOf x) :=
    (Classical.choose_spec (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ x))).2
  have hiOf_eq {j : Fin k} {x : X} (hx : x ∈ B j) : iOf x = j := by
    by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (hx_mem x) hx
  let c : ℝ := ∏ j : Fin k,
    if hj : j = i then 1
    else νs j (fun u ↦ τ ⟨u.1, Finset.mem_compl.mpr fun hu ↦
      Finset.disjoint_left.mp (hdisj hj) u.2 hu⟩)
  have hρ_ext (s : ↥(B i) → Fin q) : ρ (extendPin (B i) τ s) = νs i s * c := by
    rw [hρ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · refine congrArg (νs i) (funext fun u ↦ ?_)
      exact extendPin_mem' (B i) τ s u.2
    · dsimp only [c]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceDIte, one_mul]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [hji, ↓reduceDIte]
      refine congrArg (νs j) (funext fun u ↦ ?_)
      have hu_not : u.1 ∉ B i := fun hu ↦ Finset.disjoint_left.mp (hdisj hji) u.2 hu
      rw [extendPin_notMem' (B i) τ s hu_not]
  have hext_bij : pinMass ρ (B i)ᶜ τ = ∑ s : ↥(B i) → Fin q, ρ (extendPin (B i) τ s) := by
    rw [pinMass_def]
    refine Finset.sum_bij (fun σ _ u ↦ σ u.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun σ₁ h₁ σ₂ h₂ heq ↦ funext fun x ↦ ?_)
      (fun s _ ↦ ⟨extendPin (B i) τ s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ↦ by
          have hv : v.1 ∉ B i := Finset.mem_compl.mp v.2
          exact extendPin_notMem' (B i) τ s hv⟩,
        funext fun u ↦ extendPin_mem' (B i) τ s u.2⟩)
      (fun σ hσ ↦ congrArg ρ (funext fun x ↦ ?_))
    · by_cases hx : x ∈ B i
      · exact congrFun heq ⟨x, hx⟩
      · exact ((Finset.mem_filter.mp h₁).2 ⟨x, Finset.mem_compl.mpr hx⟩).trans
          ((Finset.mem_filter.mp h₂).2 ⟨x, Finset.mem_compl.mpr hx⟩).symm
    · by_cases hx : x ∈ B i
      · exact (extendPin_mem' (B i) τ (fun u ↦ σ u.1) hx).symm
      · rw [extendPin_notMem' (B i) τ (fun u ↦ σ u.1) hx]
        exact (Finset.mem_filter.mp hσ).2 ⟨x, Finset.mem_compl.mpr hx⟩
  have hpin_eq : pinMass ρ (B i)ᶜ τ = c := by
    rw [hext_bij]; simp_rw [hρ_ext, ← Finset.sum_mul, (hνs i).sum_eq_one, one_mul]
  ext s
  rw [restrictDist_eq_marginal', marginalSpinDist_def, pinMass_def]
  have huniq :
      (∑ x ∈ Finset.univ.filter (fun x : X → Fin q ↦ ∀ u : ↥(B i), x u.1 = s u),
          condSpinDist ρ (B i)ᶜ τ x) =
        condSpinDist ρ (B i)ᶜ τ (extendPin (B i) τ s) := by
    refine Finset.sum_eq_single (extendPin (B i) τ s) (fun x hx hne ↦ ?_) (fun hnot ↦
      absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun (u : ↥(B i)) ↦ extendPin_mem' (B i) τ s u.2⟩) hnot)
    by_cases hcompl : ∀ v : ((B i)ᶜ : Finset X), x v.1 = τ v
    · exfalso; refine hne (funext fun v ↦ ?_)
      by_cases hv : v ∈ B i
      · rw [extendPin_mem' (B i) τ s hv]
        exact (Finset.mem_filter.mp hx).2 ⟨v, hv⟩
      · rw [extendPin_notMem' (B i) τ s hv]
        exact hcompl ⟨v, Finset.mem_compl.mpr hv⟩
    · rw [condSpinDist_def]; dsimp only
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hcompl
  rw [huniq, condSpinDist_def]; dsimp only
  have hag : ∀ v : ((B i)ᶜ : Finset X), extendPin (B i) τ s v.1 = τ v := fun v ↦ by
    have hv : v.1 ∉ B i := Finset.mem_compl.mp v.2
    exact extendPin_notMem' (B i) τ s hv
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hag h, hρ_ext, hpin_eq,
    mul_div_cancel_right₀ _ (hpin_eq ▸ hτ).ne']

end ProductHelpers

/-! ### 2. Component Factorization of Restricted Buffered Marginals -/

section ComponentFactorization

private lemma isInducedComponent_pairwise_disjoint {V : Type*} (G : SimpleGraph V) (W : Finset V)
    {R₁ R₂ : Finset V} (h1 : IsInducedComponent G W R₁) (h2 : IsInducedComponent G W R₂)
    (hne : R₁ ≠ R₂) : Disjoint R₁ R₂ := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  exact hne (Finset.Subset.antisymm
    (h2.subset_of_connected h1.1 h1.2.2.1 ⟨x, hx1, hx2⟩)
    (h1.subset_of_connected h2.1 h2.2.2.1 ⟨x, hx2, hx1⟩))

private lemma mem_filter_classical {α : Type*} {s : Finset α} {p : α → Prop} {x : α} :
    x ∈ @Finset.filter α p (Classical.decPred p) s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter α p (Classical.decPred p) s x

private lemma restrictDist_bufU_prod_comps {n D q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (T_U : Finset ↥(bufU G D))
    (τ : (T_Uᶜ : Finset ↥(bufU G D)) → Fin q)
    (hτ : 0 < pinMass
      (marginalSpinDist (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q))))
        (bufU G D)) T_Uᶜ τ) :
    let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
    let ν := marginalSpinDist μ (bufU G D)
    let T : Finset (Fin n) := T_U.map ⟨Subtype.val, Subtype.val_injective⟩
    let W : Finset (Fin n) := bufS G D ∪ T
    let GoodComps : Finset (Finset (Fin n)) :=
      @Finset.filter (Finset (Fin n))
        (fun R ↦ IsInducedComponent G W R ∧ (R ∩ T).Nonempty)
        (Classical.decPred _) Finset.univ
    let B : Finset (Fin n) → Finset ↥T_U := fun R ↦ Finset.univ.filter fun u ↦ u.1.1 ∈ R
    ∃ (νs : ∀ R : ↥GoodComps, (↥(B R.1) → Fin q) → ℝ),
      (∀ R : ↥GoodComps, IsProbDist (νs R)) ∧
      (∀ σ : ↥T_U → Fin q, restrictDist ν T_U τ σ = ∏ R : ↥GoodComps, νs R (fun u ↦ σ u.1)) := by
  classical
  intro μ ν T W GoodComps B
  let Comps : Finset (Finset (Fin n)) :=
    @Finset.filter (Finset (Fin n)) (fun R ↦ IsInducedComponent G W R)
      (Classical.decPred _) Finset.univ
  have hComps_disj : ∀ {R₁ R₂ : Finset (Fin n)},
      R₁ ∈ Comps → R₂ ∈ Comps → R₁ ≠ R₂ → Disjoint R₁ R₂ := fun h1 h2 hne ↦
    isInducedComponent_pairwise_disjoint G W (mem_filter_classical.mp h1).2
      (mem_filter_classical.mp h2).2 hne
  have hComps_cover : ∀ v ∈ W, ∃ R ∈ Comps, v ∈ R := fun v hv ↦ by
    obtain ⟨R, hR, hvR⟩ := exists_isInducedComponent_mem G W hv
    exact ⟨R, mem_filter_classical.mpr ⟨Finset.mem_univ _, hR⟩, hvR⟩
  have hW_compl_iff (v : Fin n) : v ∈ Wᶜ ↔ ∃ hvU : v ∈ bufU G D, ⟨v, hvU⟩ ∈ T_Uᶜ := by
    simp only [Finset.mem_compl, W, Finset.mem_union, not_or, T, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hvS, hvT⟩
      have hvU : v ∈ bufU G D := mem_bufU.mpr hvS
      exact ⟨hvU, fun h ↦ hvT ⟨⟨v, hvU⟩, h, rfl⟩⟩
    · rintro ⟨hvU, hvT⟩
      refine ⟨mem_bufU.mp hvU, ?_⟩
      rintro ⟨u, hu, huv⟩
      exact hvT ((Subtype.ext huv : u = ⟨v, hvU⟩) ▸ hu)
  let τ_W : (Wᶜ : Finset (Fin n)) → Fin q := fun v ↦
    let h := (hW_compl_iff v.1).mp v.2
    τ ⟨⟨v.1, h.1⟩, h.2⟩
  let Ω_all := properListColorings G (fun _ ↦ (Finset.univ : Finset (Fin q)))
  let Ω_τ := Ω_all.filter fun x ↦ ∀ v : (Wᶜ : Finset (Fin n)), x v.1 = τ_W v
  have hx₀_ex : ∃ x₀ ∈ Ω_τ, True := by
    have hpin_pos : 0 < ∑ x ∈ Finset.univ.filter
        (fun x : Fin n → Fin q ↦ ∀ v : (Wᶜ : Finset (Fin n)), x v.1 = τ_W v), μ x := by
      have heq : pinMass ν T_Uᶜ τ =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin q ↦
            ∀ v : (Wᶜ : Finset (Fin n)), x v.1 = τ_W v), μ x := by
        rw [pinMass_def, sum_marginalSpinDist_filter_eq']
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h v ↦ h ⟨⟨v.1, _⟩, _⟩, fun h u ↦ ?_⟩
        have huW : u.1.1 ∈ Wᶜ := (hW_compl_iff u.1.1).mpr ⟨u.1.2, u.2⟩
        exact (h ⟨u.1.1, huW⟩).trans (congrArg τ (Subtype.ext (Subtype.ext rfl)))
      rwa [← heq]
    by_contra hno
    have h0 : ∑ x ∈ Finset.univ.filter
        (fun x : Fin n → Fin q ↦ ∀ v : (Wᶜ : Finset (Fin n)), x v.1 = τ_W v), μ x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        by_cases hxΩ : x ∈ Ω_all
        · exact absurd ⟨x, Finset.mem_filter.mpr ⟨hxΩ, (Finset.mem_filter.mp hx).2⟩, trivial⟩ hno
        · exact uniformListColoringDist_of_notMem hxΩ
    linarith
  obtain ⟨x₀, hx₀, _⟩ := hx₀_ex
  have hx₀_prop := mem_properListColorings.mp (Finset.mem_filter.mp hx₀).1
  have hx₀_pin := (Finset.mem_filter.mp hx₀).2
  let L_W : Fin n → Finset (Fin q) := fun v ↦ effectiveList G (fun _ ↦ Finset.univ) Wᶜ τ_W v
  let Ω_R (R : Finset (Fin n)) :=
    properListColorings (G.induce (R : Set (Fin n))) (fun w ↦ L_W w.1)
  have hΩR_pos (R : Finset (Fin n)) (hR : R ∈ Comps) : 0 < (Ω_R R).card := by
    refine Finset.card_pos.mpr ⟨fun w ↦ x₀ w.1, mem_properListColorings.mpr ⟨fun w ↦ ?_,
      fun a b hab ↦ hx₀_prop.2 a.1 b.1 hab⟩⟩
    refine mem_effectiveList_iff.mpr ⟨Finset.mem_univ _, fun z hadj ↦ ?_⟩
    rw [← hx₀_pin z]
    exact (hx₀_prop.2 w.1 z.1 hadj).symm
  have hcard_prod : ∀ (S_R : ∀ R : ↥Comps, Finset (↥R.1 → Fin q)),
      (∀ R : ↥Comps, S_R R ⊆ Ω_R R.1) →
      (Ω_τ.filter fun x ↦ ∀ R : ↥Comps, (fun w : ↥R.1 ↦ x w.1) ∈ S_R R).card =
        ∏ R : ↥Comps, (S_R R).card := by
    intro S_R hSR
    let A := Ω_τ.filter fun x ↦ ∀ R : ↥Comps, (fun w : ↥R.1 ↦ x w.1) ∈ S_R R
    let R_of (v : Fin n) (hv : v ∈ W) : ↥Comps :=
      ⟨(hComps_cover v hv).choose, (hComps_cover v hv).choose_spec.1⟩
    have hv_mem (v : Fin n) (hv : v ∈ W) : v ∈ (R_of v hv).1 :=
      (hComps_cover v hv).choose_spec.2
    have hRof_eq {R : ↥Comps} {v : Fin n} (hv : v ∈ W) (hvR : v ∈ R.1) : R_of v hv = R := by
      by_contra hne
      exact Finset.disjoint_left.mp (hComps_disj (R_of v hv).2 R.2 (Subtype.coe_ne_coe.mpr hne))
        (hv_mem v hv) hvR
    have hψ_eq (ψ : ∀ R : ↥Comps, ↥(S_R R)) {R₁ R₂ : ↥Comps} (h : R₁ = R₂) {v : Fin n}
        (h1 : v ∈ R₁.1) (h2 : v ∈ R₂.1) : (ψ R₁).1 ⟨v, h1⟩ = (ψ R₂).1 ⟨v, h2⟩ := by
      subst h; rfl
    let e : ↥A ≃ ∀ R : ↥Comps, ↥(S_R R) :=
      { toFun := fun x R ↦ ⟨fun w ↦ x.1 w.1, (Finset.mem_filter.mp x.2).2 R⟩
        invFun := fun ψ ↦ ⟨fun v ↦
          if hv : v ∈ W then (ψ (R_of v hv)).1 ⟨v, hv_mem v hv⟩
          else τ_W ⟨v, Finset.mem_compl.mpr hv⟩, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_properListColorings.mpr
              ⟨fun _ ↦ Finset.mem_univ _, fun a b hab ↦ ?_⟩, fun v ↦ ?_⟩, fun R ↦ ?_⟩
            · by_cases ha : a ∈ W <;> by_cases hb : b ∈ W
              · simp only [ha, hb, ↓reduceDIte]
                have hRa : IsInducedComponent G W (R_of a ha).1 :=
                  (mem_filter_classical.mp (R_of a ha).2).2
                have hbRa : b ∈ (R_of a ha).1 := hRa.2.2.2 a (hv_mem a ha) b hb hab
                have hReq : R_of b hb = R_of a ha := hRof_eq hb hbRa
                have hmemΩ := mem_properListColorings.mp (hSR (R_of a ha) (ψ (R_of a ha)).2)
                rw [hψ_eq ψ hReq (hv_mem b hb) hbRa]
                exact hmemΩ.2 ⟨a, hv_mem a ha⟩ ⟨b, hbRa⟩ hab
              · simp only [ha, hb, ↓reduceDIte]
                have hmemΩ := mem_properListColorings.mp (hSR (R_of a ha) (ψ (R_of a ha)).2)
                exact ((mem_effectiveList_iff.mp (hmemΩ.1 ⟨a, hv_mem a ha⟩)).2
                  ⟨b, Finset.mem_compl.mpr hb⟩ hab).symm
              · simp only [ha, hb, ↓reduceDIte]
                have hmemΩ := mem_properListColorings.mp (hSR (R_of b hb) (ψ (R_of b hb)).2)
                exact (mem_effectiveList_iff.mp (hmemΩ.1 ⟨b, hv_mem b hb⟩)).2
                  ⟨a, Finset.mem_compl.mpr ha⟩ hab.symm
              · simp only [ha, hb, ↓reduceDIte]
                rw [← hx₀_pin ⟨a, Finset.mem_compl.mpr ha⟩, ← hx₀_pin ⟨b, Finset.mem_compl.mpr hb⟩]
                exact hx₀_prop.2 a b hab
            · have hv : v.1 ∉ W := Finset.mem_compl.mp v.2
              simp [hv]
            · have hRW : R.1 ⊆ W := (mem_filter_classical.mp R.2).2.1
              have hfun : (fun w : ↥R.1 ↦
                  if hw : w.1 ∈ W then (ψ (R_of w.1 hw)).1 ⟨w.1, hv_mem w.1 hw⟩
                  else τ_W ⟨w.1, Finset.mem_compl.mpr hw⟩) = (ψ R).1 := funext fun w ↦ by
                have hw := hRW w.2
                simp only [hw, ↓reduceDIte]
                exact hψ_eq ψ (hRof_eq hw w.2) (hv_mem w.1 hw) w.2
              rw [hfun]; exact (ψ R).2⟩
        left_inv := fun x ↦ Subtype.ext (funext fun v ↦ by
          by_cases hv : v ∈ W
          · simp [hv]
          · simp only [hv, ↓reduceDIte]
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2
              ⟨v, Finset.mem_compl.mpr hv⟩ |>.symm)
        right_inv := fun ψ ↦ funext fun R ↦ Subtype.ext (funext fun w ↦ by
          have hRW : R.1 ⊆ W := (mem_filter_classical.mp R.2).2.1
          have hw := hRW w.2
          simp only [hw, ↓reduceDIte]
          exact hψ_eq ψ (hRof_eq hw w.2) (hv_mem w.1 hw) w.2) }
    rw [← Fintype.card_coe A, Fintype.card_congr e, Fintype.card_pi]
    exact Finset.prod_congr rfl fun R _ ↦ Fintype.card_coe (S_R R)
  have hΩτ_card : Ω_τ.card = ∏ R : ↥Comps, (Ω_R R.1).card := by
    have h1 := hcard_prod (fun R ↦ Ω_R R.1) (fun _ ↦ Finset.Subset.rfl)
    have hfilt : Ω_τ.filter (fun x ↦ ∀ R : ↥Comps, (fun w : ↥R.1 ↦ x w.1) ∈ Ω_R R.1) = Ω_τ := by
      refine Finset.filter_true_of_mem fun x hx R ↦ ?_
      have hx_prop := mem_properListColorings.mp (Finset.mem_filter.mp hx).1
      have hx_pin := (Finset.mem_filter.mp hx).2
      refine mem_properListColorings.mpr ⟨fun w ↦ mem_effectiveList_iff.mpr ⟨Finset.mem_univ _,
        fun z hadj ↦ ?_⟩, fun a b hab ↦ hx_prop.2 a.1 b.1 hab⟩
      rw [← hx_pin z]; exact (hx_prop.2 w.1 z.1 hadj).symm
    rwa [hfilt] at h1
  let Ω_R_ext (R : Finset (Fin n)) (s : ↥(B R) → Fin q) : Finset (↥R → Fin q) :=
    (Ω_R R).filter fun φ ↦ ∀ u : ↥(B R), φ ⟨u.1.1.1, (Finset.mem_filter.mp u.2).2⟩ = s u
  let νs : ∀ R : ↥GoodComps, (↥(B R.1) → Fin q) → ℝ := fun R s ↦
    ((Ω_R_ext R.1 s).card : ℝ) / ((Ω_R R.1).card : ℝ)
  have hνs_prob : ∀ R : ↥GoodComps, IsProbDist (νs R) := fun R ↦ by
    have hRC : R.1 ∈ Comps :=
      mem_filter_classical.mpr ⟨Finset.mem_univ _, (mem_filter_classical.mp R.2).2.1⟩
    have hpos : (0 : ℝ) < (Ω_R R.1).card := Nat.cast_pos.mpr (hΩR_pos R.1 hRC)
    refine ⟨fun s ↦ div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
    rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
    have hsum_eq : ∑ s : ↥(B R.1) → Fin q, (Ω_R_ext R.1 s).card = (Ω_R R.1).card := by
      have heq := Finset.sum_card_fiberwise_eq_card_filter (Ω_R R.1) Finset.univ
        (fun φ (u : ↥(B R.1)) ↦ φ ⟨u.1.1.1, (Finset.mem_filter.mp u.2).2⟩)
      rw [Finset.filter_true_of_mem (fun _ _ ↦ Finset.mem_univ _)] at heq
      refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ congrArg Finset.card ?_) heq
      ext φ; simp only [Ω_R_ext, Finset.mem_filter, funext_iff]
    exact_mod_cast hsum_eq
  refine ⟨νs, hνs_prob, fun σ ↦ ?_⟩
  have hGood_sub : GoodComps ⊆ Comps := fun R hR ↦
    mem_filter_classical.mpr ⟨Finset.mem_univ _, (mem_filter_classical.mp hR).2.1⟩
  have hpin_eq : pinMass ν T_Uᶜ τ = (Ω_τ.card : ℝ) / (Ω_all.card : ℝ) := by
    have hμ_ite (x : Fin n → Fin q) : μ x = if x ∈ Ω_all then (Ω_all.card : ℝ)⁻¹ else 0 := by
      by_cases hx : x ∈ Ω_all
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]; exact uniformListColoringDist_of_mem hx
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]; exact uniformListColoringDist_of_notMem hx
    rw [pinMass_def, sum_marginalSpinDist_filter_eq']
    have hfilt : (Finset.univ.filter (fun x : Fin n → Fin q ↦
        ∀ u : (T_Uᶜ : Finset ↥(bufU G D)), x u.1.1 = τ u)).filter (· ∈ Ω_all) = Ω_τ := by
      ext x; simp only [Ω_τ, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun v ↦ h1 ⟨⟨v.1, _⟩, _⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨fun u ↦ ?_, h1⟩⟩
      exact (h2 ⟨u.1.1, (hW_compl_iff u.1.1).mpr ⟨u.1.2, u.2⟩⟩).trans
        (congrArg τ (Subtype.ext (Subtype.ext rfl)))
    rw [Finset.sum_congr rfl (fun x _ ↦ hμ_ite x), ← Finset.sum_filter, hfilt,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hΩ_all_pos : 0 < Ω_all.card := Finset.card_pos.mpr ⟨x₀, (Finset.mem_filter.mp hx₀).1⟩
  have hΩτ_pos : 0 < Ω_τ.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  let Ω_τσ := Ω_τ.filter fun x ↦ ∀ u : ↥T_U, x u.1.1 = σ u
  have hν_ext : ν (extendPin T_U τ σ) = (Ω_τσ.card : ℝ) / (Ω_all.card : ℝ) := by
    have hμ_ite (x : Fin n → Fin q) : μ x = if x ∈ Ω_all then (Ω_all.card : ℝ)⁻¹ else 0 := by
      by_cases hx : x ∈ Ω_all
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]; exact uniformListColoringDist_of_mem hx
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]; exact uniformListColoringDist_of_notMem hx
    dsimp only [ν]
    rw [marginalSpinDist_def, pinMass_def, Finset.sum_congr rfl (fun x _ ↦ hμ_ite x),
      ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter (fun x : Fin n → Fin q ↦
        ∀ u : ↥(bufU G D), x u.1 = extendPin T_U τ σ u)).filter (· ∈ Ω_all) = Ω_τσ := by
      ext x; simp only [Ω_τσ, Ω_τ, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h2, fun v ↦ ?_⟩, fun u ↦ ?_⟩
        · have hv := h1 ⟨v.1, ((hW_compl_iff v.1).mp v.2).1⟩
          have hvT : ⟨v.1, ((hW_compl_iff v.1).mp v.2).1⟩ ∉ T_U :=
            Finset.mem_compl.mp ((hW_compl_iff v.1).mp v.2).2
          rw [extendPin_notMem' T_U τ σ hvT] at hv
          exact hv.trans (congrArg τ (Subtype.ext rfl))
        · exact (h1 u.1).trans (extendPin_mem' T_U τ σ u.2)
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨fun u ↦ ?_, h1⟩
        by_cases huT : u ∈ T_U
        · rw [extendPin_mem' T_U τ σ huT]; exact h3 ⟨u, huT⟩
        · have huW : u.1 ∈ Wᶜ := (hW_compl_iff u.1).mpr ⟨u.2, Finset.mem_compl.mpr huT⟩
          rw [extendPin_notMem' T_U τ σ huT]
          exact (h2 ⟨u.1, huW⟩).trans (congrArg τ (Subtype.ext (Subtype.ext rfl)))
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hrestrict_eq : restrictDist ν T_U τ σ = (Ω_τσ.card : ℝ) / (Ω_τ.card : ℝ) := by
    rw [restrictDist_eq_marginal', marginalSpinDist_def, pinMass_def]
    have huniq :
        (∑ y ∈ Finset.univ.filter (fun y : ↥(bufU G D) → Fin q ↦ ∀ u : ↥T_U, y u.1 = σ u),
            condSpinDist ν T_Uᶜ τ y) =
          condSpinDist ν T_Uᶜ τ (extendPin T_U τ σ) := by
      refine Finset.sum_eq_single (extendPin T_U τ σ) (fun y hy hne ↦ ?_) (fun hnot ↦
        absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun (u : ↥T_U) ↦ extendPin_mem' T_U τ σ u.2⟩) hnot)
      by_cases hcompl : ∀ v : (T_Uᶜ : Finset ↥(bufU G D)), y v.1 = τ v
      · exfalso; refine hne (funext fun u ↦ ?_)
        by_cases hu : u ∈ T_U
        · rw [extendPin_mem' T_U τ σ hu]
          exact (Finset.mem_filter.mp hy).2 ⟨u, hu⟩
        · rw [extendPin_notMem' T_U τ σ hu]
          exact hcompl ⟨u, Finset.mem_compl.mpr hu⟩
      · rw [condSpinDist_def]; dsimp only
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hcompl
    rw [huniq, condSpinDist_def]; dsimp only
    have hag : ∀ v : (T_Uᶜ : Finset ↥(bufU G D)), extendPin T_U τ σ v.1 = τ v := fun v ↦ by
      have hv : v.1 ∉ T_U := Finset.mem_compl.mp v.2
      exact extendPin_notMem' T_U τ σ hv
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hag h, hν_ext, hpin_eq,
      div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hΩ_all_pos.ne')]
  let S_R : ∀ R : ↥Comps, Finset (↥R.1 → Fin q) := fun R ↦
    if hR : R.1 ∈ GoodComps then Ω_R_ext R.1 (fun u ↦ σ u.1) else Ω_R R.1
  have hΩτσ_eq : Ω_τσ = Ω_τ.filter fun x ↦ ∀ R : ↥Comps, (fun w : ↥R.1 ↦ x w.1) ∈ S_R R := by
    ext x; simp only [Ω_τσ, Finset.mem_filter]
    constructor
    · rintro ⟨hxτ, hxσ⟩
      refine ⟨hxτ, fun R ↦ ?_⟩
      by_cases hRG : R.1 ∈ GoodComps
      · simp only [S_R, hRG, ↓reduceDIte]
        refine Finset.mem_filter.mpr ⟨?_, fun u ↦ hxσ u.1⟩
        have hx_prop := mem_properListColorings.mp (Finset.mem_filter.mp hxτ).1
        have hx_pin := (Finset.mem_filter.mp hxτ).2
        exact mem_properListColorings.mpr ⟨fun w ↦ mem_effectiveList_iff.mpr ⟨Finset.mem_univ _,
          fun z hadj ↦ by rw [← hx_pin z]; exact (hx_prop.2 w.1 z.1 hadj).symm⟩,
          fun a b hab ↦ hx_prop.2 a.1 b.1 hab⟩
      · simp only [S_R, hRG, ↓reduceDIte]
        have hx_prop := mem_properListColorings.mp (Finset.mem_filter.mp hxτ).1
        have hx_pin := (Finset.mem_filter.mp hxτ).2
        exact mem_properListColorings.mpr ⟨fun w ↦ mem_effectiveList_iff.mpr ⟨Finset.mem_univ _,
          fun z hadj ↦ by rw [← hx_pin z]; exact (hx_prop.2 w.1 z.1 hadj).symm⟩,
          fun a b hab ↦ hx_prop.2 a.1 b.1 hab⟩
    · rintro ⟨hxτ, hSR⟩
      refine ⟨hxτ, fun u ↦ ?_⟩
      have huW : u.1.1 ∈ W := Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩)
      obtain ⟨R, hRC, huR⟩ := hComps_cover u.1.1 huW
      have hRG : R ∈ GoodComps := mem_filter_classical.mpr
        ⟨Finset.mem_univ _, (mem_filter_classical.mp hRC).2,
          ⟨u.1.1, Finset.mem_inter.mpr ⟨huR, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩⟩⟩
      have hmem := hSR ⟨R, hRC⟩
      simp only [S_R, hRG, ↓reduceDIte, Ω_R_ext, Finset.mem_filter] at hmem
      exact hmem.2 ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huR⟩⟩
  have hSR_sub : ∀ R : ↥Comps, S_R R ⊆ Ω_R R.1 := fun R ↦ by
    dsimp only [S_R]; split_ifs
    · exact Finset.filter_subset _ _
    · exact Finset.Subset.rfl
  rw [hrestrict_eq, hΩτσ_eq, hcard_prod S_R hSR_sub, hΩτ_card]
  push_cast
  rw [← Finset.prod_div_distrib]
  have hprod_split :
      (∏ R : ↥Comps, ((S_R R).card : ℝ) / ((Ω_R R.1).card : ℝ)) =
        ∏ R : ↥Comps, if h : R.1 ∈ GoodComps then νs ⟨R.1, h⟩ (fun u ↦ σ u.1) else 1 := by
    refine Finset.prod_congr rfl fun R _ ↦ ?_
    by_cases hRG : R.1 ∈ GoodComps
    · simp [S_R, hRG, νs]
    · have hne : ((Ω_R R.1).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hΩR_pos R.1 R.2)).ne'
      simp [S_R, hRG, div_self hne]
  rw [hprod_split, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun R : ↥Comps ↦ R.1 ∈ GoodComps)]
  have hnot_good :
      (∏ R ∈ Finset.univ.filter (fun R : ↥Comps ↦ R.1 ∉ GoodComps),
        if h : R.1 ∈ GoodComps then νs ⟨R.1, h⟩ (fun u ↦ σ u.1) else 1) = 1 :=
    Finset.prod_eq_one fun R hR ↦ by
      have hnot : R.1 ∉ GoodComps := (Finset.mem_filter.mp hR).2
      simp [hnot]
  rw [hnot_good, mul_one]
  refine Finset.prod_bij (fun R hR ↦ ⟨R.1, (Finset.mem_filter.mp hR).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥GoodComps → Finset (Fin n)) h))
    (fun R _ ↦ ⟨⟨R.1, hGood_sub R.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, R.2⟩,
      Subtype.ext rfl⟩)
    (fun R hR ↦ by simp [(Finset.mem_filter.mp hR).2])

end ComponentFactorization

/-! ### 3. Deterministic and High-Probability Buffered Entropic Factorization -/

section BufferedEntropicMain

private lemma ent_le_of_prod_bounded {X : Type*} [Fintype X] [DecidableEq X] {q k : ℕ}
    {ρ : (X → Fin q) → ℝ} (hρ_prob : IsProbDist ρ) {b M : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 2)
    (hρ_mb : IsMarginallyBounded ρ b) (hρ_conn : HasConnectedCondSupports ρ)
    (B : Fin k → Finset X) (hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hB_cov : Finset.univ.biUnion B = Finset.univ)
    (hB_pos : ∀ i, 1 ≤ (B i).card) (hB_le : ∀ i, ((B i).card : ℝ) ≤ M)
    (νs : ∀ i : Fin k, (↥(B i) → Fin q) → ℝ) (hνs : ∀ i, IsProbDist (νs i))
    (hprod : ∀ σ : X → Fin q, ρ σ = ∏ i : Fin k, νs i (fun u ↦ σ u.1))
    {g : (X → Fin q) → ℝ} (hg : ∀ σ, 0 ≤ g σ) :
    spinEnt ρ g ≤ (4 * b ^ (-(3 * M + 1))) * ∑ u : X, condSpinEnt ρ {u} g := by
  have htens := tensor_product_entropic_factorization B hB_disj hB_cov νs hνs hprod hg
  have hcomp_bound (i : Fin k) :
      condSpinEnt ρ (B i) g ≤ (4 * b ^ (-(3 * M + 1))) * ∑ u ∈ B i, condSpinEnt ρ {u} g := by
    have hνi_eq : νs i = marginalSpinDist ρ (B i) :=
      (marginalSpinDist_of_prod B hB_disj hB_cov νs hνs hprod i).symm
    have hνi_mb : IsMarginallyBounded (νs i) b :=
      hνi_eq ▸ isMarginallyBounded_marginalSpinDist hρ_mb (B i)
    have hνi_conn : HasConnectedCondSupports (νs i) :=
      hνi_eq ▸ HasConnectedCondSupports.marginal hρ_prob.nonneg hρ_conn (B i)
    have hBi_pos : 1 ≤ Fintype.card ↥(B i) := by rw [Fintype.card_coe]; exact hB_pos i
    have hconst_le :
        4 * b ^ (-(3 * (Fintype.card ↥(B i) : ℤ) + 1)) ≤ 4 * b ^ (-(3 * M + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Real.rpow_intCast b (-(3 * (Fintype.card ↥(B i) : ℤ) + 1))]
      refine Real.rpow_le_rpow_of_exponent_ge hb0 (by linarith) ?_
      push_cast; rw [Fintype.card_coe]; linarith [hB_le i]
    rw [condSpinEnt_def]
    have hsub (τ_i : ((B i)ᶜ : Finset X) → Fin q) :
        marginalSpinDist ρ (B i)ᶜ τ_i * spinEnt (condSpinDist ρ (B i)ᶜ τ_i) g ≤
          marginalSpinDist ρ (B i)ᶜ τ_i *
            ((4 * b ^ (-(3 * M + 1))) *
              ∑ u ∈ B i, condSpinEnt (condSpinDist ρ (B i)ᶜ τ_i) {u} g) := by
      rcases eq_or_lt_of_le (pinMass_nonneg hρ_prob.nonneg (B i)ᶜ τ_i) with h0i | hτi
      · simp [marginalSpinDist_def, ← h0i]
      · refine mul_le_mul_of_nonneg_left ?_ hτi.le
        have hrest_eq : restrictDist ρ (B i) τ_i = νs i :=
          restrictDist_of_prod B hB_disj hB_cov νs hνs hprod i hτi
        have hfac := entropic_factorization_of_isMarginallyBounded (hνs i) hBi_pos
          hb0 hb1 hνi_mb hνi_conn (f := fun s ↦ g (extendPin (B i) τ_i s)) (fun _ ↦ hg _)
        rw [← hrest_eq, spinEnt_restrictDist] at hfac
        have hsum_u :
            (∑ u : ↥(B i),
                condSpinEnt (restrictDist ρ (B i) τ_i) {u}
                  (fun s ↦ g (extendPin (B i) τ_i s))) =
              ∑ u ∈ B i, condSpinEnt (condSpinDist ρ (B i)ᶜ τ_i) {u} g := by
          rw [← Finset.sum_attach (B i)]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [condSpinEnt_restrictDist hρ_prob (B i) hτi {u} g, Finset.map_singleton]; rfl
        rw [hsum_u] at hfac
        exact hfac.trans (mul_le_mul_of_nonneg_right hconst_le (Finset.sum_nonneg fun u _ ↦
          condSpinEnt_nonneg (isProbDist_condSpinDist hρ_prob hτi) {u} hg))
    refine (Finset.sum_le_sum fun τ_i _ ↦ hsub τ_i).trans_eq ?_
    simp_rw [mul_left_comm (marginalSpinDist ρ (B i)ᶜ _) (4 * b ^ (-(3 * M + 1))), ← Finset.mul_sum]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u hu ↦ sum_marginalSpinDist_mul_condSpinEnt hρ_prob
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_compl.mpr hu)) g
  have htot := htens.trans (Finset.sum_le_sum fun i _ ↦ hcomp_bound i)
  rwa [← Finset.mul_sum, ← Finset.sum_biUnion (fun i _ j _ hij ↦ hB_disj hij), hB_cov] at htot

private lemma good_subset_condSpinEnt_le {n D q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hq3 : 3 ≤ q) (hqD : D + 2 ≤ q)
    (hcompTU : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n))))
    (K : ℝ) (T_U : Finset ↥(bufU G D))
    (hgood : ∀ R : Finset (Fin n),
      IsInducedComponent G (bufS G D ∪ T_U.map ⟨Subtype.val, Subtype.val_injective⟩) R →
        (R.card : ℝ) ≤ K * Real.log n)
    {f : (↥(bufU G D) → Fin q) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
    let ν := marginalSpinDist μ (bufU G D)
    let b : ℝ := 1 / (q : ℝ) ^ (D + 1)
    condSpinEnt ν T_U f ≤
      (4 * b ^ (-(3 * (K * Real.log n) + 1))) * ∑ u ∈ T_U, condSpinEnt ν {u} f := by
  intro μ ν b
  have hμ_prob : IsProbDist μ :=
    isProbDist_uniformListColoringDist_of_bufS_treeOrUnicyclic G hq3 (by omega) hcompTU
  have hν_prob : IsProbDist ν := isProbDist_marginalSpinDist hμ_prob (bufU G D)
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 / 2 := by
    dsimp [b]; rw [one_div_le (by positivity) (by norm_num), one_div_one_div]
    have h2q : (2 : ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
    calc (2 : ℝ) ≤ q := h2q
      _ = (q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℝ) ^ (D + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_add_left 1 D)
  have hmb_ν : IsMarginallyBounded ν b := buffered_marginal_boundedness G hqD
  have hext : ∀ τ ∈ properListColorings (G.induce (bufU G D : Set (Fin n))) (fun _ ↦ Finset.univ),
      ∃ σ ∈ properListColorings G (fun _ ↦ (Finset.univ : Finset (Fin q))),
        ∀ u : bufU G D, σ u.1 = τ u :=
    fun _ hτ ↦ exists_properListColoring_extend_bufU G hq3 (by omega) hcompTU hτ
  have hconn_ν : HasConnectedCondSupports ν := (buffered_conditional_connectivity G hqD hext).1
  rw [condSpinEnt_def]
  have hterm (τ : (T_Uᶜ : Finset ↥(bufU G D)) → Fin q) :
      marginalSpinDist ν T_Uᶜ τ * spinEnt (condSpinDist ν T_Uᶜ τ) f ≤
        marginalSpinDist ν T_Uᶜ τ *
          ((4 * b ^ (-(3 * (K * Real.log n) + 1))) *
            ∑ u ∈ T_U, condSpinEnt (condSpinDist ν T_Uᶜ τ) {u} f) := by
    rcases eq_or_lt_of_le (pinMass_nonneg hν_prob.nonneg T_Uᶜ τ) with h0 | hτ
    · simp [marginalSpinDist_def, ← h0]
    · refine mul_le_mul_of_nonneg_left ?_ hτ.le
      let ρ := restrictDist ν T_U τ
      let g : (↥T_U → Fin q) → ℝ := fun σ ↦ f (extendPin T_U τ σ)
      have hg : ∀ σ, 0 ≤ g σ := fun σ ↦ hf _
      have hρ_prob : IsProbDist ρ := isProbDist_restrictDist hν_prob T_U hτ
      have hρ_mb : IsMarginallyBounded ρ b := isMarginallyBounded_restrictDist hν_prob hmb_ν T_U hτ
      have hρ_conn : HasConnectedCondSupports ρ :=
        hasConnectedCondSupports_restrictDist hν_prob hconn_ν T_U hτ
      rw [← spinEnt_restrictDist ν T_U τ f]
      let T : Finset (Fin n) := T_U.map ⟨Subtype.val, Subtype.val_injective⟩
      let W : Finset (Fin n) := bufS G D ∪ T
      let GoodComps : Finset (Finset (Fin n)) :=
        @Finset.filter (Finset (Fin n))
          (fun R ↦ IsInducedComponent G W R ∧ (R ∩ T).Nonempty)
          (Classical.decPred _) Finset.univ
      let B : Finset (Fin n) → Finset ↥T_U := fun R ↦ Finset.univ.filter fun u ↦ u.1.1 ∈ R
      obtain ⟨νs, hνs_prob, hprod⟩ := restrictDist_bufU_prod_comps G T_U τ hτ
      let eC : Fin GoodComps.card ≃ ↥GoodComps :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe GoodComps)).symm
      let B_fin : Fin GoodComps.card → Finset ↥T_U := fun i ↦ B (eC i).1
      have hB_disj : Pairwise fun i j ↦ Disjoint (B_fin i) (B_fin j) := by
        intro i j hij
        have hne : (eC i).1 ≠ (eC j).1 := Subtype.coe_ne_coe.mpr (eC.injective.ne hij)
        have hR1 : IsInducedComponent G W (eC i).1 := (mem_filter_classical.mp (eC i).2).2.1
        have hR2 : IsInducedComponent G W (eC j).1 := (mem_filter_classical.mp (eC j).2).2.1
        have hdisj := isInducedComponent_pairwise_disjoint G W hR1 hR2 hne
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hu1).2
          (Finset.mem_filter.mp hu2).2
      have hB_cov : Finset.univ.biUnion B_fin = Finset.univ := by
        ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        have huW : u.1.1 ∈ W := Finset.mem_union_right _ (Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩)
        obtain ⟨R, hR, huR⟩ := exists_isInducedComponent_mem G W huW
        have hRG : R ∈ GoodComps := mem_filter_classical.mpr ⟨Finset.mem_univ _, hR,
          ⟨u.1.1, Finset.mem_inter.mpr ⟨huR, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩⟩⟩
        exact ⟨eC.symm ⟨R, hRG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [eC] using huR⟩⟩
      have hB_pos : ∀ i, 1 ≤ (B_fin i).card := fun i ↦ Finset.card_pos.mpr <| by
        obtain ⟨x, hx⟩ := (mem_filter_classical.mp (eC i).2).2.2
        obtain ⟨hxR, hxT⟩ := Finset.mem_inter.mp hx
        obtain ⟨u, huU, hux⟩ := Finset.mem_map.mp hxT
        exact ⟨⟨u, huU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hux' : u.1 = x := hux
          change u.1 ∈ (eC i).1; rw [hux']; exact hxR⟩⟩
      have hB_le : ∀ i, ((B_fin i).card : ℝ) ≤ K * Real.log n := fun i ↦ by
        have hcard_R : (B_fin i).card ≤ (eC i).1.card :=
          Finset.card_le_card_of_injOn (fun u ↦ u.1.1)
            (fun u hu ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2)
            (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
        exact (Nat.cast_le.mpr hcard_R).trans
          (hgood (eC i).1 (mem_filter_classical.mp (eC i).2).2.1)
      have hprod' : ∀ σ : ↥T_U → Fin q,
          ρ σ = ∏ i : Fin GoodComps.card, νs (eC i) (fun u ↦ σ u.1) :=
        fun σ ↦ (hprod σ).trans (Fintype.prod_equiv eC _ _ (fun _ ↦ rfl)).symm
      have htot := ent_le_of_prod_bounded hρ_prob hb0 hb1 hρ_mb hρ_conn B_fin hB_disj hB_cov
        hB_pos hB_le (fun i ↦ νs (eC i)) (fun i ↦ hνs_prob (eC i)) hprod' hg
      refine htot.trans_eq (congrArg _ ?_)
      rw [← Finset.sum_attach T_U]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [condSpinEnt_restrictDist hν_prob T_U hτ {u} f, Finset.map_singleton]
      rfl
  refine (Finset.sum_le_sum fun τ _ ↦ hterm τ).trans_eq ?_
  simp_rw [mul_left_comm (marginalSpinDist ν T_Uᶜ _) (4 * b ^ (-(3 * (K * Real.log n) + 1))),
    ← Finset.mul_sum]
  refine congrArg ((4 * b ^ (-(3 * (K * Real.log n) + 1))) * ·) ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u hu ↦ sum_marginalSpinDist_mul_condSpinEnt hν_prob
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_compl.mpr hu)) f

private lemma sum_powersetCard_sum_mem_pos {V : Type*} [Fintype V] {r : ℕ}
    (hr : 1 ≤ r) (g : V → ℝ) :
    ∑ S ∈ Finset.univ.powersetCard r, ∑ v ∈ S, g v =
      (Nat.choose (Fintype.card V - 1) (r - 1) : ℝ) * ∑ v : V, g v := by
  classical
  trans ∑ S ∈ Finset.univ.powersetCard r, ∑ v : V, if v ∈ S then g v else 0
  · exact Finset.sum_congr rfl fun S _ ↦ by
      rw [← Finset.sum_filter (p := (· ∈ S))]; simp
  · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
    have hbij : ((Finset.univ.powersetCard r).filter (v ∈ ·)).card =
        ((Finset.univ.erase v).powersetCard (r - 1)).card :=
      Finset.card_bij (fun S _ ↦ S.erase v)
        (fun S hS ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_erase.mpr
          ⟨Finset.subset_univ _, Finset.notMem_erase v S⟩, by
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hS).2,
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2]⟩)
        (fun S₁ hS₁ S₂ hS₂ h ↦ by
          rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2, h,
            Finset.insert_erase (Finset.mem_filter.mp hS₂).2])
        fun T hT ↦
          have hvT : v ∉ T := fun h ↦
            (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 h)).1 rfl
          ⟨insert v T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem hvT, (Finset.mem_powersetCard.mp hT).2]; omega⟩,
            Finset.mem_insert_self v T⟩, Finset.erase_insert hvT⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]

private lemma choose_pred_div_choose {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    (Nat.choose (N - 1) (r - 1) : ℝ) / (Nat.choose N r : ℝ) = (r : ℝ) / (N : ℝ) := by
  have hmul := Nat.add_one_mul_choose_eq (N - 1) (r - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel hr1] at hmul
  have hmul_r : (N : ℝ) * (Nat.choose (N - 1) (r - 1) : ℝ) =
      (Nat.choose N r : ℝ) * (r : ℝ) := by exact_mod_cast hmul
  have hcN : (Nat.choose N r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrN).ne'
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hcN hN]; linarith

/-- **Deterministic buffered entropic factorization (`prop:buffered-entropic-factorization`)**:
for a graph `G : SimpleGraph (Fin n)` (`1 ≤ n`, `3 ≤ q`, `D + 2 ≤ q`), if every component of
`G[bufS G D]` is tree-or-unicyclic, `μ` is `γ`-spectrally independent (`0 ≤ γ`),
`2 * ⌈4γ/b²⌉ ≤ r` (`r = ⌊ζ |U|⌋`), `(n : ℝ) ^ (-2 : ℝ) ≤ r / (2 |U|)`, the `r`-subset failure
fraction `smallBlockFailProb G D ζ K ≤ n ^ (-(a + 2))`, and `C_r ≤ n ^ a`, then `ν = μ_U`
satisfies single-site entropic factorization with constant
`C_LD = 2 * C_r * (4 * b ^ (-(3 * (K * Real.log n) + 1)))` and relaxation time at most `C_LD`. -/
theorem buffered_entropic_factorization {n D q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hq3 : 3 ≤ q) (hqD : D + 2 ≤ q) (hn1 : 1 ≤ n)
    (hcompTU : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n))))
    {γ ζ K a : ℝ} (hγ : 0 ≤ γ) (hζ1 : ζ ≤ 1)
    (hsi : IsSpectrallyIndependent
      (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))) γ)
    (hr2 : 2 * Nat.ceil (4 * γ / (1 / (q : ℝ) ^ (D + 1)) ^ 2) ≤
      Nat.floor (ζ * ((bufU G D).card : ℝ)))
    (hr_lb : (n : ℝ) ^ (-2 : ℝ) ≤
      (Nat.floor (ζ * ((bufU G D).card : ℝ)) : ℝ) / (2 * ((bufU G D).card : ℝ)))
    (hfail : smallBlockFailProb G D ζ K ≤ (n : ℝ) ^ (-(a + 2)))
    (hCr : blockEntropicConstant (bufU G D).card (Nat.floor (ζ * ((bufU G D).card : ℝ)))
        (Nat.ceil (4 * γ / (1 / (q : ℝ) ^ (D + 1)) ^ 2)) ≤ (n : ℝ) ^ a) :
    let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
    let ν := marginalSpinDist μ (bufU G D)
    let b := 1 / (q : ℝ) ^ (D + 1)
    let r := Nat.floor (ζ * ((bufU G D).card : ℝ))
    let R₀ := Nat.ceil (4 * γ / b ^ 2)
    let C_r := blockEntropicConstant (bufU G D).card r R₀
    let C_LD := 2 * C_r * (4 * b ^ (-(3 * (K * Real.log n) + 1)))
    0 < C_LD ∧
      (∀ f : (↥(bufU G D) → Fin q) → ℝ, (∀ x, 0 ≤ f x) →
        spinEnt ν f ≤ C_LD * ∑ u : ↥(bufU G D), condSpinEnt ν {u} f) ∧
      discRelaxationTime ν (singleSiteContinuousGen ν) ≤ C_LD := by
  classical
  intro μ ν b r R₀ C_r C_LD
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hrpow_pos : 0 < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hr_ratio_pos : 0 < (r : ℝ) / (2 * ((bufU G D).card : ℝ)) := lt_of_lt_of_le hrpow_pos hr_lb
  have hr_pos : 0 < (r : ℝ) := by
    by_contra hle; push Not at hle
    have hr0 : (r : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg r)
    rw [hr0, zero_div] at hr_ratio_pos; exact lt_irrefl 0 hr_ratio_pos
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hr_pos
  have hU_pos : 0 < ((bufU G D).card : ℝ) := by
    by_contra hle; push Not at hle
    have hU0 : ((bufU G D).card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [hU0, mul_zero, div_zero] at hr_ratio_pos; exact lt_irrefl 0 hr_ratio_pos
  have hrN : r ≤ (bufU G D).card :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hζ1)
  have hR₀_eq : R₀ = Nat.ceil (4 * γ / (1 / (q : ℝ) ^ (D + 1)) ^ 2) := rfl
  have hr2' : 2 * R₀ ≤ r := hR₀_eq ▸ hr2
  have hRr : R₀ < r := by omega
  have hCr_pos : 0 < C_r := blockEntropicConstant_pos hRr hrN
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 / 2 := by
    dsimp [b]; rw [one_div_le (by positivity) (by norm_num), one_div_one_div]
    have h2q : (2 : ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
    calc (2 : ℝ) ≤ q := h2q
      _ = (q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℝ) ^ (D + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_add_left 1 D)
  have hCLD_pos : 0 < C_LD := mul_pos (mul_pos (by norm_num) hCr_pos)
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos hb0 _))
  have hμ_prob : IsProbDist μ :=
    isProbDist_uniformListColoringDist_of_bufS_treeOrUnicyclic G hq3 (by omega) hcompTU
  have hν_prob : IsProbDist ν := isProbDist_marginalSpinDist hμ_prob (bufU G D)
  have hmb_ν : IsMarginallyBounded ν b := buffered_marginal_boundedness G hqD
  have hsi_ν : IsSpectrallyIndependent ν γ :=
    buffered_distribution_spectral_independence (bufU G D) hsi
  have hent_f : ∀ f : (↥(bufU G D) → Fin q) → ℝ, (∀ x, 0 ≤ f x) →
      spinEnt ν f ≤ C_LD * ∑ u : ↥(bufU G D), condSpinEnt ν {u} f := by
    intro f hf
    have hblk := entropic_factorization_of_gt_ceil hν_prob hγ hsi_ν hb0 hb1 hmb_ν (r := r)
      hRr (by rw [Fintype.card_coe]; exact hrN) hf
    rw [Fintype.card_coe] at hblk
    let GoodU := ((Finset.univ : Finset ↥(bufU G D)).powersetCard r).filter fun T_U ↦
      ∀ R : Finset (Fin n),
        IsInducedComponent G (bufS G D ∪ T_U.map ⟨Subtype.val, Subtype.val_injective⟩) R →
          (R.card : ℝ) ≤ K * Real.log n
    let BadU := ((Finset.univ : Finset ↥(bufU G D)).powersetCard r).filter fun T_U ↦
      ¬ ∀ R : Finset (Fin n),
        IsInducedComponent G (bufS G D ∪ T_U.map ⟨Subtype.val, Subtype.val_injective⟩) R →
          (R.card : ℝ) ≤ K * Real.log n
    let M_K : ℝ := 4 * b ^ (-(3 * (K * Real.log n) + 1))
    have hgood_sum : ∑ T_U ∈ GoodU, condSpinEnt ν T_U f ≤
        M_K * ((Nat.choose ((bufU G D).card - 1) (r - 1) : ℝ) *
          ∑ u : ↥(bufU G D), condSpinEnt ν {u} f) := by
      have hle1 : ∑ T_U ∈ GoodU, condSpinEnt ν T_U f ≤
          ∑ T_U ∈ GoodU, M_K * ∑ u ∈ T_U, condSpinEnt ν {u} f :=
        Finset.sum_le_sum fun T_U hT ↦
          good_subset_condSpinEnt_le G hq3 hqD hcompTU K T_U (Finset.mem_filter.mp hT).2 hf
      rw [← Finset.mul_sum] at hle1
      refine hle1.trans (mul_le_mul_of_nonneg_left ?_ (by dsimp [M_K]; positivity))
      have hsub : GoodU ⊆ Finset.univ.powersetCard r := Finset.filter_subset _ _
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun T_U _ _ ↦
        Finset.sum_nonneg fun u _ ↦ condSpinEnt_nonneg hν_prob {u} hf).trans_eq ?_
      have hps := sum_powersetCard_sum_mem_pos hr1 (fun u : ↥(bufU G D) ↦ condSpinEnt ν {u} f)
      rw [Fintype.card_coe] at hps
      exact hps
    have hbad_sum : ∑ T_U ∈ BadU, condSpinEnt ν T_U f ≤ (BadU.card : ℝ) * spinEnt ν f := by
      refine (Finset.sum_le_sum fun T_U _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have hcr := spinEnt_chain_rule hν_prob T_U f
      have hbh_nn : ∀ x : ↥(bufU G D) → Fin q, 0 ≤ blockHeatBath ν T_U f x := fun x ↦ by
        rw [blockHeatBath_def]
        by_cases h0 : pinMass ν T_Uᶜ (fun v ↦ x v.1) = 0
        · simp [spinExpect_condSpinDist_eq_div, h0]
        · exact spinExpect_nonneg (isProbDist_condSpinDist hν_prob
            (lt_of_le_of_ne (pinMass_nonneg hν_prob.nonneg _ _) (Ne.symm h0))).nonneg hf
      linarith [spinEnt_nonneg hν_prob hbh_nn]
    have hbad_card :
        (BadU.card : ℝ) / (Nat.choose (bufU G D).card r : ℝ) = smallBlockFailProb G D ζ K := by
      rw [smallBlockFailProb_def]
      dsimp only
      have hr_eq : Nat.floor (ζ * ((bufU G D).card : ℝ)) = r := rfl
      rw [hr_eq]
      congr 1; norm_cast
      refine Finset.card_bij (fun T_U _ ↦ T_U.map ⟨Subtype.val, Subtype.val_injective⟩)
        (fun T_U hT ↦ ?_) (fun _ _ _ _ h ↦ Finset.map_injective _ h) (fun T hT ↦ ?_)
      · obtain ⟨hTU, hnot⟩ := Finset.mem_filter.mp hT
        push Not at hnot
        obtain ⟨R, hR, hRgt⟩ := hnot
        exact mem_filter_classical.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun _ hx ↦ by
          obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2,
          (Finset.card_map _).trans (Finset.mem_powersetCard.mp hTU).2⟩, R, hR, hRgt⟩
      · obtain ⟨hTU, R, hR, hRgt⟩ := mem_filter_classical.mp hT
        obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hTU
        let T_U : Finset ↥(bufU G D) := Finset.univ.filter fun u : ↥(bufU G D) ↦ u.1 ∈ T
        have hmap : T_U.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
          ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, T_U]
          exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x, hTsub hx⟩, hx, rfl⟩⟩
        refine ⟨T_U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          fun h ↦ lt_irrefl _ ((h R (hmap ▸ hR)).trans_lt hRgt)⟩, hmap⟩
        rw [← Finset.card_map (s := T_U) ⟨Subtype.val, Subtype.val_injective⟩, hmap, hTcard]
    have hsplit_all :
        ∑ T_U ∈ (Finset.univ : Finset ↥(bufU G D)).powersetCard r, condSpinEnt ν T_U f =
          (∑ T_U ∈ GoodU, condSpinEnt ν T_U f) + ∑ T_U ∈ BadU, condSpinEnt ν T_U f :=
      (Finset.sum_filter_add_sum_filter_not
        ((Finset.univ : Finset ↥(bufU G D)).powersetCard r) (fun T_U ↦ ∀ R : Finset (Fin n),
          IsInducedComponent G (bufS G D ∪ T_U.map ⟨Subtype.val, Subtype.val_injective⟩) R →
            (R.card : ℝ) ≤ K * Real.log n)
        (fun T_U ↦ condSpinEnt ν T_U f)).symm
    have hch_pos : (0 : ℝ) < (Nat.choose (bufU G D).card r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hrN)
    have hblk' : ((r : ℝ) / ((bufU G D).card : ℝ)) * spinEnt ν f ≤
        C_r * (M_K * (((r : ℝ) / ((bufU G D).card : ℝ)) * ∑ u : ↥(bufU G D), condSpinEnt ν {u} f) +
          smallBlockFailProb G D ζ K * spinEnt ν f) := by
      refine hblk.trans ?_
      rw [hsplit_all, div_mul_eq_mul_div, mul_div_assoc]
      change C_r * _ ≤ _
      refine mul_le_mul_of_nonneg_left ?_ hCr_pos.le
      rw [add_div]
      refine add_le_add ?_ ?_
      · calc (∑ T_U ∈ GoodU, condSpinEnt ν T_U f) / (Nat.choose (bufU G D).card r : ℝ)
            ≤ (M_K * ((Nat.choose ((bufU G D).card - 1) (r - 1) : ℝ) *
                ∑ u : ↥(bufU G D), condSpinEnt ν {u} f)) / (Nat.choose (bufU G D).card r : ℝ) :=
              div_le_div_of_nonneg_right hgood_sum hch_pos.le
          _ = M_K * (((Nat.choose ((bufU G D).card - 1) (r - 1) : ℝ) /
                  (Nat.choose (bufU G D).card r : ℝ)) *
                ∑ u : ↥(bufU G D), condSpinEnt ν {u} f) := by ring
          _ = M_K * (((r : ℝ) / ((bufU G D).card : ℝ)) *
                ∑ u : ↥(bufU G D), condSpinEnt ν {u} f) := by
              rw [choose_pred_div_choose hr1 hrN]
      · rw [← hbad_card, div_mul_eq_mul_div]
        exact (div_le_div_iff_of_pos_right hch_pos).mpr hbad_sum
    have hfail_nn : 0 ≤ smallBlockFailProb G D ζ K := by
      rw [smallBlockFailProb_def]; positivity
    have hbad_coeff : C_r * smallBlockFailProb G D ζ K ≤
        (r : ℝ) / (2 * ((bufU G D).card : ℝ)) := by
      calc C_r * smallBlockFailProb G D ζ K
          ≤ (n : ℝ) ^ a * (n : ℝ) ^ (-(a + 2)) :=
            mul_le_mul hCr hfail hfail_nn (Real.rpow_nonneg hn0.le _)
        _ = (n : ℝ) ^ (-2 : ℝ) := by
            rw [← Real.rpow_add hn0]; congr 1; ring
        _ ≤ (r : ℝ) / (2 * ((bufU G D).card : ℝ)) := hr_lb
    have hent_nn : 0 ≤ spinEnt ν f := spinEnt_nonneg hν_prob hf
    have hsub_ent : ((r : ℝ) / (2 * ((bufU G D).card : ℝ))) * spinEnt ν f ≤
        C_r * M_K * ((r : ℝ) / ((bufU G D).card : ℝ)) *
          ∑ u : ↥(bufU G D), condSpinEnt ν {u} f := by
      have hbad_le : C_r * (smallBlockFailProb G D ζ K * spinEnt ν f) ≤
          ((r : ℝ) / (2 * ((bufU G D).card : ℝ))) * spinEnt ν f := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hbad_coeff hent_nn
      have hsplit_r :
          ((r : ℝ) / ((bufU G D).card : ℝ)) * spinEnt ν f =
            ((r : ℝ) / (2 * ((bufU G D).card : ℝ))) * spinEnt ν f +
            ((r : ℝ) / (2 * ((bufU G D).card : ℝ))) * spinEnt ν f := by
        ring
      linarith
    have hdiv_pos : 0 < (r : ℝ) / (2 * ((bufU G D).card : ℝ)) := hr_ratio_pos
    have hmul_eq : C_r * M_K * ((r : ℝ) / ((bufU G D).card : ℝ)) =
        ((r : ℝ) / (2 * ((bufU G D).card : ℝ))) * C_LD := by
      dsimp [C_LD, M_K]
      field_simp [hU_pos.ne']
    rw [hmul_eq, mul_assoc] at hsub_ent
    exact le_of_mul_le_mul_left hsub_ent hdiv_pos
  exact ⟨hCLD_pos, hent_f,
    discRelaxationTime_le_of_entropic_factorization hν_prob hCLD_pos.le hent_f⟩

/-- Explicit polynomial upper bound `C_LD ≤ n ^ B` for
`B = a + 3 * K * Real.log (1 / b) + 3` (`prop:buffered-entropic-factorization`). -/
theorem buffered_entropic_factorization_rpow_le {n D q : ℕ} {C_r K a : ℝ}
    (hq1 : 1 ≤ q) (hn1 : 1 ≤ n)
    (hCr : C_r ≤ (n : ℝ) ^ a) (hCr_nn : 0 ≤ C_r)
    (hb_n : 8 * (q : ℝ) ^ (D + 1) ≤ (n : ℝ) ^ 3) :
    let b : ℝ := 1 / (q : ℝ) ^ (D + 1)
    2 * C_r * (4 * b ^ (-(3 * (K * Real.log n) + 1))) ≤
      (n : ℝ) ^ (a + 3 * K * Real.log (1 / b) + 3) := by
  intro b
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hb0 : 0 < b := by dsimp [b]; positivity
  have h1b_pos : 0 < 1 / b := one_div_pos.mpr hb0
  have h1b_eq : 1 / b = (q : ℝ) ^ (D + 1) := by dsimp [b]; rw [one_div_one_div]
  have hrpow_b : b ^ (-(3 * (K * Real.log n) + 1)) =
      (1 / b) * (n : ℝ) ^ (3 * K * Real.log (1 / b)) := by
    rw [show -(3 * (K * Real.log n) + 1) = (-1 : ℝ) + -(3 * K * Real.log n) by ring,
      Real.rpow_add hb0, Real.rpow_neg_one, ← one_div, Real.rpow_neg hb0.le,
      ← Real.inv_rpow hb0.le, ← one_div, Real.rpow_def_of_pos h1b_pos,
      Real.rpow_def_of_pos hn0]
    congr 1; congr 1; ring
  rw [hrpow_b]
  have hlhs : 2 * C_r * (4 * ((1 / b) * (n : ℝ) ^ (3 * K * Real.log (1 / b)))) =
      (8 * (q : ℝ) ^ (D + 1)) * C_r * (n : ℝ) ^ (3 * K * Real.log (1 / b)) := by
    rw [h1b_eq]; ring
  rw [hlhs]
  have hbound : (8 * (q : ℝ) ^ (D + 1)) * C_r * (n : ℝ) ^ (3 * K * Real.log (1 / b)) ≤
      (n : ℝ) ^ 3 * (n : ℝ) ^ a * (n : ℝ) ^ (3 * K * Real.log (1 / b)) := by
    gcongr
  refine hbound.trans_eq ?_
  rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
  congr 1; ring

private lemma tendsto_inter_four_of_tendsto_one {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    (μ : ∀ n, Measure (α n)) [∀ n, IsProbabilityMeasure (μ n)]
    (A B C D : ∀ n, Set (α n))
    (hAm : ∀ n, MeasurableSet (A n)) (hBm : ∀ n, MeasurableSet (B n))
    (hCm : ∀ n, MeasurableSet (C n)) (hDm : ∀ n, MeasurableSet (D n))
    (hA : Tendsto (fun n ↦ (μ n).real (A n)) atTop (𝓝 1))
    (hB : Tendsto (fun n ↦ (μ n).real (B n)) atTop (𝓝 1))
    (hC : Tendsto (fun n ↦ (μ n).real (C n)) atTop (𝓝 1))
    (hD : Tendsto (fun n ↦ (μ n).real (D n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (μ n).real (A n ∩ B n ∩ C n ∩ D n)) atTop (𝓝 1) := by
  have hcompl {E : ∀ n, Set (α n)} (hEm : ∀ n, MeasurableSet (E n))
      (hE : Tendsto (fun n ↦ (μ n).real (E n)) atTop (𝓝 1)) :
      Tendsto (fun n ↦ (μ n).real (E n)ᶜ) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hE
    simp only [sub_self] at ht
    exact ht.congr fun n ↦ (probReal_compl_eq_one_sub (hEm n)).symm
  have hAc := hcompl hAm hA
  have hBc := hcompl hBm hB
  have hCc := hcompl hCm hC
  have hDc := hcompl hDm hD
  have hsum0 : Tendsto (fun n ↦ (μ n).real (A n)ᶜ + (μ n).real (B n)ᶜ +
      (μ n).real (C n)ᶜ + (μ n).real (D n)ᶜ) atTop (𝓝 0) := by
    simpa using ((hAc.add hBc).add hCc).add hDc
  have hunion0 : Tendsto (fun n ↦ (μ n).real (A n ∩ B n ∩ C n ∩ D n)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    have hsub : (A n ∩ B n ∩ C n ∩ D n)ᶜ ⊆ (A n)ᶜ ∪ (B n)ᶜ ∪ (C n)ᶜ ∪ (D n)ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_inter_iff, not_and] at hx
      simp only [Set.mem_union, Set.mem_compl_iff]
      tauto
    calc (μ n).real (A n ∩ B n ∩ C n ∩ D n)ᶜ
        ≤ (μ n).real ((A n)ᶜ ∪ (B n)ᶜ ∪ (C n)ᶜ ∪ (D n)ᶜ) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (μ n).real ((A n)ᶜ ∪ (B n)ᶜ ∪ (C n)ᶜ) + (μ n).real (D n)ᶜ := measureReal_union_le _ _
      _ ≤ ((μ n).real ((A n)ᶜ ∪ (B n)ᶜ) + (μ n).real (C n)ᶜ) + (μ n).real (D n)ᶜ :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (μ n).real (A n)ᶜ + (μ n).real (B n)ᶜ + (μ n).real (C n)ᶜ + (μ n).real (D n)ᶜ :=
          add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
  refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hunion0 :
    Tendsto (fun n ↦ 1 - (μ n).real (A n ∩ B n ∩ C n ∩ D n)ᶜ) atTop (𝓝 1)).congr fun n ↦ ?_
  rw [probReal_compl_eq_one_sub ((((hAm n).inter (hBm n)).inter (hCm n)).inter (hDm n))]; ring

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) := by
  have h := (_root_.isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  exact (h.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp

/-- **High-probability buffered entropic factorization (`prop:buffered-entropic-factorization`)**:
for fixed `η > 0`, there exists `d₀ > 1` (depending only on `η`) such that for all `d ≥ d₀`,
`C_SI > 0`, and `q ≥ max 3 (D + 2)`, if `G ~ G(n, d/n)` is `(C_SI * log n)`-spectrally
independent with probability tending to `1`, then there exist `p ∈ (0, 1)` and constants
`K, B > 0` depending only on `η, d, q, C_SI` such that with probability tending to `1`, `ν = μ_U`
satisfies entropic factorization with positive constant
`0 < C_LD = 2 * C_r * (4 * b ^ (-(3 * (K * Real.log n) + 1))) ≤ n ^ B` and relaxation time
`discRelaxationTime ν (singleSiteContinuousGen ν) ≤ C_LD`. -/
theorem buffered_entropic_factorization_high_prob {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℝ, 1 < d₀ ∧ ∀ d ≥ d₀,
      let D := erCutoffD η d
      ∀ C_SI : ℝ, 0 < C_SI →
      ∀ q : ℕ, 3 ≤ q → D + 2 ≤ q →
      Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
        {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
          IsSpectrallyIndependent
            (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q))))
            (C_SI * Real.log n)}) atTop (𝓝 1) →
      ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ ∃ K B : ℝ, 0 < K ∧ 0 < B ∧
        Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
          {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
            let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
            let ν := marginalSpinDist μ (bufU G D)
            let b := 1 / (q : ℝ) ^ (D + 1)
            let r := Nat.floor (((p : ℝ) / 4) * ((bufU G D).card : ℝ))
            let R₀ := Nat.ceil (4 * (C_SI * Real.log n) / b ^ 2)
            let C_r := blockEntropicConstant (bufU G D).card r R₀
            let C_LD := 2 * C_r * (4 * b ^ (-(3 * (K * Real.log n) + 1)))
            0 < C_LD ∧
              (∀ f : (↥(bufU G D) → Fin q) → ℝ, (∀ x, 0 ≤ f x) →
                spinEnt ν f ≤ C_LD * ∑ u : ↥(bufU G D), condSpinEnt ν {u} f) ∧
              discRelaxationTime ν (singleSiteContinuousGen ν) ≤ C_LD ∧
              C_LD ≤ (n : ℝ) ^ B}) atTop (𝓝 1) := by
  obtain ⟨d₀, hd₀1, hperc⟩ := buffered_percolation hη
  refine ⟨d₀, hd₀1, ?_⟩
  intro d hd D C_SI hCSI q hq3 hqD hsi_prob
  have hd0 : 0 < d := zero_lt_one.trans (lt_of_lt_of_le hd₀1 hd)
  obtain ⟨p, hp0, hp1, hjoint_all, K₁, C, hK₁, hC, _, hfail_TU⟩ := hperc d hd
  let b : ℝ := 1 / (q : ℝ) ^ (D + 1)
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hb_lt1 : b < 1 := by
    dsimp [b]; rw [div_lt_one (by positivity)]
    have h2q : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
    exact one_lt_pow₀ h2q (Nat.succ_ne_zero D)
  let ζ : ℝ := (p : ℝ) / 4
  have hζ0 : 0 < ζ := by dsimp [ζ]; positivity
  have hζ1 : ζ ≤ 1 := by dsimp [ζ]; linarith [p.2.2]
  have h4ζ_gt1 : 1 < 4 / ζ := by
    rw [one_lt_div hζ0]; dsimp [ζ]; linarith [p.2.2]
  let a : ℝ := (4 * C_SI / b ^ 2 + 2) * Real.log (4 / ζ) + 2
  have ha0 : 0 < a := by
    have hlog_pos : 0 < Real.log (4 / ζ) := Real.log_pos h4ζ_gt1
    dsimp [a]; positivity
  let J : ℝ := a + 3
  have hJ : a + 2 < J := by dsimp [J]; linarith
  obtain ⟨K, hK, hjoint_J⟩ := hjoint_all J (by positivity)
  let B : ℝ := a + 3 * K * Real.log (1 / b) + 3
  have hB : 0 < B := by
    have hlog1b : 0 < Real.log (1 / b) := Real.log_pos ((one_lt_div hb0).mpr hb_lt1)
    dsimp [B]; positivity
  refine ⟨p, hp0, hp1, K, B, hK, hB, ?_⟩
  let c_d : ℝ := Real.exp (-d) / 2
  have hcd : 0 < c_d := by dsimp [c_d]; positivity
  have hU_prob : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
      {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
        c_d * (n : ℝ) ≤ ((bufU G D).card : ℝ)}) atTop (𝓝 1) :=
    buffered_isolated_card_lower_bound hd0
  have hTU_prob := (buffered_percolation_good_prob_ge hfail_TU).2
  have hsmall_zero := (small_block_size_bound (D := D) (d := d) p hp0 hcd hJ hjoint_J hU_prob).2
  have hsmall_one : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
      {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
        smallBlockFailProb G D ζ K ≤ (n : ℝ) ^ (-(a + 2))}) atTop (𝓝 1) := by
    have hcompl0 : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
        {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
          smallBlockFailProb G D ζ K ≤ (n : ℝ) ^ (-(a + 2))}ᶜ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall_zero
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
      refine measureReal_mono (fun G hG inst ↦ ?_) (measure_ne_top _ _)
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hG
      push Not at hG
      obtain ⟨inst', hlt⟩ := hG
      rwa [show @smallBlockFailProb n G inst D ζ K = @smallBlockFailProb n G inst' D ζ K from
        smallBlockFailProb_congr_decidable G inst inst' D ζ K]
    refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl0 :
      Tendsto (fun n ↦ 1 - (G(Fin n, erEdgeProb d n)).real
        {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
          smallBlockFailProb G D ζ K ≤ (n : ℝ) ^ (-(a + 2))}ᶜ) atTop (𝓝 1)).congr fun n ↦ ?_
    rw [probReal_compl_eq_one_sub ((Set.toFinite _).measurableSet)]; ring
  let EvU (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | ∀ [DecidableRel G.Adj], c_d * (n : ℝ) ≤ ((bufU G D).card : ℝ)}
  let EvTU (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | ∀ [DecidableRel G.Adj], ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      (∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))) ∧ (R.card : ℝ) ≤ K₁ * Real.log n}
  let EvSmall (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | ∀ [DecidableRel G.Adj], smallBlockFailProb G D ζ K ≤ (n : ℝ) ^ (-(a + 2))}
  let EvSI (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | ∀ [DecidableRel G.Adj], IsSpectrallyIndependent
      (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))) (C_SI * Real.log n)}
  let EvTarget (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | ∀ [DecidableRel G.Adj],
      let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
      let ν := marginalSpinDist μ (bufU G D)
      let r := Nat.floor (ζ * ((bufU G D).card : ℝ))
      let R₀ := Nat.ceil (4 * (C_SI * Real.log n) / b ^ 2)
      let C_r := blockEntropicConstant (bufU G D).card r R₀
      let C_LD := 2 * C_r * (4 * b ^ (-(3 * (K * Real.log n) + 1)))
      0 < C_LD ∧
        (∀ f : (↥(bufU G D) → Fin q) → ℝ, (∀ x, 0 ≤ f x) →
          spinEnt ν f ≤ C_LD * ∑ u : ↥(bufU G D), condSpinEnt ν {u} f) ∧
        discRelaxationTime ν (singleSiteContinuousGen ν) ≤ C_LD ∧
        C_LD ≤ (n : ℝ) ^ B}
  have hinter1 := tendsto_inter_four_of_tendsto_one (fun n ↦ G(Fin n, erEdgeProb d n))
    EvU EvTU EvSmall EvSI (fun _ ↦ (Set.toFinite _).measurableSet)
    (fun _ ↦ (Set.toFinite _).measurableSet) (fun _ ↦ (Set.toFinite _).measurableSet)
    (fun _ ↦ (Set.toFinite _).measurableSet) hU_prob hTU_prob hsmall_one hsi_prob
  have hlog_ev : ∀ᶠ n : ℕ in atTop,
      Real.log n / (n : ℝ) ≤ (ζ * c_d / 2) / (8 * C_SI / b ^ 2 + 4) :=
    tendsto_log_div_self_atTop.eventually (Iic_mem_nhds (by positivity))
  let N₀ : ℕ := max 2 (max (Nat.ceil (2 / (ζ * c_d)))
    (max (Nat.ceil (4 / ζ)) (Nat.ceil (8 * (q : ℝ) ^ (D + 1)))))
  have hev_sub : ∀ᶠ n : ℕ in atTop,
      EvU n ∩ EvTU n ∩ EvSmall n ∩ EvSI n ⊆ EvTarget n := by
    filter_upwards [eventually_ge_atTop N₀, hlog_ev] with n hn hlog_ratio
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogn : 1 / 2 ≤ Real.log n :=
      hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
    have hlogn_nn : 0 ≤ Real.log n := by linarith
    have h2_le_n : 2 / (ζ * c_d) ≤ n := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)))
    have h4ζ_le_n : 4 / ζ ≤ n := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))))
    have h8q_le_n : 8 * (q : ℝ) ^ (D + 1) ≤ n := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))))
    intro G ⟨⟨⟨hU, hTU⟩, hsmall⟩, hsi⟩ inst
    have hU_le : c_d * (n : ℝ) ≤ ((bufU G D).card : ℝ) := @hU inst
    have hU_pos : 0 < ((bufU G D).card : ℝ) := lt_of_lt_of_le (by positivity) hU_le
    let r := Nat.floor (ζ * ((bufU G D).card : ℝ))
    let R₀ := Nat.ceil (4 * (C_SI * Real.log n) / b ^ 2)
    have hζU_ge2 : 2 ≤ ζ * ((bufU G D).card : ℝ) := by
      have h1 : 2 ≤ ζ * c_d * (n : ℝ) :=
        ((div_le_iff₀ (by positivity : 0 < ζ * c_d)).mp h2_le_n).trans_eq (mul_comm _ _)
      calc (2 : ℝ) ≤ ζ * c_d * (n : ℝ) := h1
        _ = ζ * (c_d * (n : ℝ)) := by ring
        _ ≤ ζ * ((bufU G D).card : ℝ) := mul_le_mul_of_nonneg_left hU_le hζ0.le
    have hr_ge_half : (ζ / 2) * ((bufU G D).card : ℝ) ≤ (r : ℝ) := by
      have hfl := Nat.sub_one_lt_floor (ζ * ((bufU G D).card : ℝ))
      linarith
    have hr1 : 1 ≤ r := Nat.le_floor (by norm_num; linarith)
    have hrN : r ≤ (bufU G D).card :=
      Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hζ1)
    have hr_lb : (n : ℝ) ^ (-2 : ℝ) ≤ (r : ℝ) / (2 * ((bufU G D).card : ℝ)) := by
      have h1 : (n : ℝ) ^ (-2 : ℝ) ≤ ζ / 4 := by
        have hn_sq : 4 / ζ ≤ (n : ℝ) ^ 2 := h4ζ_le_n.trans (le_self_pow₀ (by exact_mod_cast hn1)
          (by norm_num))
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn0.le,
          Real.rpow_natCast, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hmul := mul_le_mul_of_nonneg_right hn_sq hζ0.le
        rw [div_mul_cancel₀ _ hζ0.ne'] at hmul
        linarith
      refine h1.trans ?_
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h2R₀_le : 2 * R₀ ≤ r := by
      have hR₀_lt : (R₀ : ℝ) < 4 * (C_SI * Real.log n) / b ^ 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1_le : (1 : ℝ) ≤ 2 * Real.log n := by linarith
      have h2R₀_real : 2 * (R₀ : ℝ) ≤ (8 * C_SI / b ^ 2 + 4) * Real.log n := by
        have h1 : (R₀ : ℝ) ≤ (4 * C_SI / b ^ 2 + 2) * Real.log n := by
          calc (R₀ : ℝ) ≤ 4 * (C_SI * Real.log n) / b ^ 2 + 1 := hR₀_lt.le
            _ = (4 * C_SI / b ^ 2) * Real.log n + 1 := by ring
            _ ≤ (4 * C_SI / b ^ 2) * Real.log n + 2 * Real.log n := by linarith
            _ = (4 * C_SI / b ^ 2 + 2) * Real.log n := by ring
        calc 2 * (R₀ : ℝ) ≤ 2 * ((4 * C_SI / b ^ 2 + 2) * Real.log n) := by linarith
          _ = (8 * C_SI / b ^ 2 + 4) * Real.log n := by ring
      have hlog_n_le : (8 * C_SI / b ^ 2 + 4) * Real.log n ≤ (ζ * c_d / 2) * (n : ℝ) := by
        have h1 := (div_le_iff₀ hn0).mp hlog_ratio
        calc (8 * C_SI / b ^ 2 + 4) * Real.log n
            ≤ (8 * C_SI / b ^ 2 + 4) * (((ζ * c_d / 2) / (8 * C_SI / b ^ 2 + 4)) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (ζ * c_d / 2) * (n : ℝ) := by
              field_simp [(by positivity : 0 < 8 * C_SI / b ^ 2 + 4).ne']
      have hr_ge : (ζ * c_d / 2) * (n : ℝ) ≤ (r : ℝ) := by
        calc (ζ * c_d / 2) * (n : ℝ) = (ζ / 2) * (c_d * (n : ℝ)) := by ring
          _ ≤ (ζ / 2) * ((bufU G D).card : ℝ) := mul_le_mul_of_nonneg_left hU_le (by positivity)
          _ ≤ (r : ℝ) := hr_ge_half
      exact_mod_cast (h2R₀_real.trans (hlog_n_le.trans hr_ge))
    have hCr_le : blockEntropicConstant (bufU G D).card r R₀ ≤ (n : ℝ) ^ a := by
      have hrem := (block_entropic_factorization_remark hr1 hrN h2R₀_le)
      have hCr1 : blockEntropicConstant (bufU G D).card r R₀ ≤
          (2 * ((bufU G D).card : ℝ) / (r : ℝ)) ^ R₀ := hrem.1.trans hrem.2
      have hratio : 2 * ((bufU G D).card : ℝ) / (r : ℝ) ≤ 4 / ζ := by
        have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr1
        rw [div_le_div_iff₀ hr_pos hζ0]
        linarith
      have hR₀_le : (R₀ : ℝ) ≤ (4 * C_SI / b ^ 2 + 2) * Real.log n := by
        have hR₀_lt : (R₀ : ℝ) < 4 * (C_SI * Real.log n) / b ^ 2 + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have h1_le : (1 : ℝ) ≤ 2 * Real.log n := by linarith
        calc (R₀ : ℝ) ≤ 4 * (C_SI * Real.log n) / b ^ 2 + 1 := hR₀_lt.le
          _ = (4 * C_SI / b ^ 2) * Real.log n + 1 := by ring
          _ ≤ (4 * C_SI / b ^ 2) * Real.log n + 2 * Real.log n := by linarith
          _ = (4 * C_SI / b ^ 2 + 2) * Real.log n := by ring
      calc blockEntropicConstant (bufU G D).card r R₀
          ≤ (2 * ((bufU G D).card : ℝ) / (r : ℝ)) ^ R₀ := hCr1
        _ ≤ (4 / ζ) ^ R₀ := pow_le_pow_left₀ (by positivity) hratio R₀
        _ = (4 / ζ) ^ (R₀ : ℝ) := (Real.rpow_natCast _ R₀).symm
        _ ≤ (4 / ζ) ^ ((4 * C_SI / b ^ 2 + 2) * Real.log n) :=
            Real.rpow_le_rpow_of_exponent_le h4ζ_gt1.le hR₀_le
        _ = (n : ℝ) ^ ((4 * C_SI / b ^ 2 + 2) * Real.log (4 / ζ)) := by
            rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hn0]
            congr 1; ring
        _ ≤ (n : ℝ) ^ a := by
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ?_
            dsimp [a]; linarith
    have hdet := buffered_entropic_factorization G hq3 hqD hn1
      (fun R hR _ ↦ (@hTU inst R hR).1) (by positivity) hζ1 (@hsi inst)
      h2R₀_le hr_lb (@hsmall inst) hCr_le
    refine ⟨hdet.1, hdet.2.1, hdet.2.2, ?_⟩
    have hb_n : 8 * (q : ℝ) ^ (D + 1) ≤ (n : ℝ) ^ 3 :=
      h8q_le_n.trans (le_self_pow₀ (by exact_mod_cast hn1) (by norm_num))
    exact buffered_entropic_factorization_rpow_le (by omega) hn1 hCr_le
      (blockEntropicConstant_pos (by omega) hrN).le hb_n
  have hbound_one :
      Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real (EvTarget n)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter1 tendsto_const_nhds
      (by filter_upwards [hev_sub] with n hn; exact measureReal_mono hn (measure_ne_top _ _))
      (Eventually.of_forall fun n ↦
        (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
          (by rw [measureReal_def, measure_univ, ENNReal.toReal_one]))
  exact hbound_one

end BufferedEntropicMain

end Papers.arxiv_2610_25391

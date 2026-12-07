module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento Rosales, Egor Maximenko,
   Dionisio Manuel Tun Molina, Juan Carlos Jimenez Cervantes, Jose Alberto Guzman Vega, Rodrigo
   Leon Morales, "Geometric Classification of Biased Quantum Capacity via Harmonic Translation",
   arXiv:2603.22336 (v1), https://arxiv.org/abs/2603.22336. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.JohnsonElias
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2603_22336.CayleyCapacity
public import Papers.arxiv_2603_22336.Defs
public import Papers.arxiv_2603_22336.DualTradeoffs
public import Papers.arxiv_2603_22336.SpectralCodes

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-!
# Geometric Classification of Biased Quantum Capacity

Formalization of Section 7 (Theorem 7.1 and Figure 1) of `arXiv:2603.22336v1` under standard
Lean axioms:
1. **Dispersive (Packing) Regime (`HasNoPositiveSubspace`, `dispersive_regime_capacity`,
   `dispersive_regime_uniform_capacity`, `dispersive_regime_singleton_witness`,
   `dispersive_regime_pair_witness`)**:
   exact Cayley independence capacity `maxPhaseCapacity F n Ω = (cayleyNoiseGraph Ω).indepNum` and
   uniform packing identity
   `maxUniformPhaseCapacity F n t = TauCeti.maxHammingCodeCard (Fintype.card F) n (2 * t + 1)`,
   together with explicit dispersive noise witnesses where `noiseDiffSet Ω` contains no
   positive-dimensional `F`-subspace.
2. **Subspace-Collapse Regime (`HasPositiveNoiseSubspace`, `subspace_collapse_regime_bound`,
   `subspace_collapse_strict_lt_full`)**:
   whenever `noiseDiffSet Ω` contains the nonzero vectors of an `r`-dimensional subspace
   `W : Submodule F (Fin n → F)` (`0 < r`), achievable phase capacity collapses exponentially via
   `maxPhaseCapacity F n Ω ≤ (Fintype.card F) ^ (n - r)`.
3. **Dual Harmonic Tradeoff Regime (`dual_tradeoff_regime_bound`,
   `dual_tradeoff_regime_asymptotic`)**:
   for dual-isolated codes `IsDualIsolated C S_X S_Z` correcting `mixedErrorFamily Ω_X Ω_Z`,
   `(Module.finrank ℂ C : ℝ) ≤ (Fintype.card F : ℝ) ^ n / √((Ω_X.card : ℝ) * (Ω_Z.card : ℝ))`
   and asymptotic rate `limsup_{n → ∞} (log_q K_n / n) ≤ 1 - (γ_X + γ_Z) / 2`.
4. **Master Geometric Classification & Structural Exhaustiveness (`geometric_classification`,
   `disp_or_subspace_dichotomy`, `regimes_two_and_three_overlap_witness`)**:
   unified Theorem 7.1 combining all three structural regimes, the exact dichotomy between
   dispersive noise and positive-dimensional subspace containment in `noiseDiffSet Ω`, and an
   explicit non-degenerate witness on `Fin 3 → ZMod 2` demonstrating that Regimes (ii) and (iii)
   occur simultaneously (`main_quantum.tex:1471` and Figure 1 note `L1509`).

## Main declarations
* `HasNoPositiveSubspace`, `HasPositiveNoiseSubspace`, `disp_or_subspace_dichotomy`
* `dispersive_regime_capacity`, `dispersive_regime_uniform_capacity`,
  `dispersive_regime_singleton_witness`, `dispersive_regime_pair_witness`
* `subspace_collapse_regime_bound`, `subspace_collapse_strict_lt_full`
* `dual_tradeoff_regime_bound`, `dual_tradeoff_regime_asymptotic`
* `geometric_classification`, `regimes_two_and_three_overlap_witness`

## Source correspondence
* `main_quantum.tex` (`arXiv:2603.22336v1`, Section 7):
  * Theorem 7.1: `dispersive_regime_capacity`,
    `dispersive_regime_uniform_capacity`, `subspace_collapse_regime_bound`,
    `dual_tradeoff_regime_bound`, `dual_tradeoff_regime_asymptotic`, `geometric_classification`
  * Figure 1 and `main_quantum.tex:1471, 1606-1610`:
    `HasNoPositiveSubspace`, `HasPositiveNoiseSubspace`, `disp_or_subspace_dichotomy`,
    `subspace_collapse_strict_lt_full`, `regimes_two_and_three_overlap_witness`

-/

public section

namespace Papers.arxiv_2603_22336

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Pointwise Topology

/-! ### 1. Structural Geometry Predicates on the Noise Difference Set -/

section StructuralPredicates

/-- Dispersive-regime predicate on a phase-error set `Ω`: the noise difference set
`noiseDiffSet Ω = (Ω - Ω) \ {0}` contains the nonzero elements of no positive-dimensional
`F`-linear subspace `W ≤ Fin n → F` (Theorem 7.1(i) and Figure 1 left panel). -/
def HasNoPositiveSubspace {F : Type*} [Field F] {n : ℕ}
    (Ω : Finset (Fin n → F)) : Prop :=
  ∀ W : Submodule F (Fin n → F),
    0 < Module.finrank F W → ¬ ((W : Set (Fin n → F)) \ {0} ⊆ noiseDiffSet Ω)

theorem hasNoPositiveSubspace_def {F : Type*} [Field F] {n : ℕ}
    (Ω : Finset (Fin n → F)) :
    HasNoPositiveSubspace Ω ↔
      ∀ W : Submodule F (Fin n → F),
        0 < Module.finrank F W → ¬ ((W : Set (Fin n → F)) \ {0} ⊆ noiseDiffSet Ω) := by
  unfold HasNoPositiveSubspace; rfl

/-- Subspace-collapse predicate on a phase-error set `Ω`: `noiseDiffSet Ω` contains all nonzero
vectors of an `F`-linear subspace `W ≤ Fin n → F` of positive dimension `0 < Module.finrank F W`
(Theorem 7.1(ii) and Figure 1 middle panel). -/
def HasPositiveNoiseSubspace {F : Type*} [Field F] {n : ℕ}
    (Ω : Finset (Fin n → F)) : Prop :=
  ∃ W : Submodule F (Fin n → F),
    0 < Module.finrank F W ∧ (W : Set (Fin n → F)) \ {0} ⊆ noiseDiffSet Ω

theorem hasPositiveNoiseSubspace_def {F : Type*} [Field F] {n : ℕ}
    (Ω : Finset (Fin n → F)) :
    HasPositiveNoiseSubspace Ω ↔
      ∃ W : Submodule F (Fin n → F),
        0 < Module.finrank F W ∧ (W : Set (Fin n → F)) \ {0} ⊆ noiseDiffSet Ω := by
  unfold HasPositiveNoiseSubspace; rfl

/-- **Structural Exhaustiveness of Phase-Noise Geometry** (`main_quantum.tex:1609`):
Every phase-error family `Ω ⊆ Fin n → F` falls into either the dispersive regime
(`HasNoPositiveSubspace Ω`) or the subspace-collapse regime (`HasPositiveNoiseSubspace Ω`), and
these two pure-phase conditions are complementary. -/
theorem disp_or_subspace_dichotomy {F : Type*} [Field F] {n : ℕ}
    (Ω : Finset (Fin n → F)) :
    (HasNoPositiveSubspace Ω ↔ ¬ HasPositiveNoiseSubspace Ω) ∧
      (HasNoPositiveSubspace Ω ∨ HasPositiveNoiseSubspace Ω) := by
  rw [hasNoPositiveSubspace_def, hasPositiveNoiseSubspace_def]
  refine ⟨⟨fun hno ⟨W, hr, hW⟩ ↦ hno W hr hW, fun hnot W hr hW ↦ hnot ⟨W, hr, hW⟩⟩, ?_⟩
  by_cases h : ∃ W : Submodule F (Fin n → F),
      0 < Module.finrank F W ∧ (W : Set (Fin n → F)) \ {0} ⊆ noiseDiffSet Ω
  · exact Or.inr h
  · exact Or.inl fun W hr hW ↦ h ⟨W, hr, hW⟩

end StructuralPredicates

/-! ### 2. Individual Regimes of Theorem 7.1 -/

section Regimes

private lemma exists_mem_ne_zero_of_finrank_pos {F : Type*} [Field F] {n : ℕ}
    {W : Submodule F (Fin n → F)} (hr : 0 < Module.finrank F W) :
    ∃ w ∈ W, w ≠ 0 := by
  by_contra hall
  push Not at hall
  have hbot : W = ⊥ := by
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨hall x, fun hx ↦ hx.symm ▸ W.zero_mem⟩
  rw [hbot, finrank_bot] at hr
  omega

/-- **Theorem 7.1(i) — Dispersive (Packing) Regime (`dispersive_regime_capacity`)**:
For any phase-error family `Ω ⊆ Fin n → F` (and in particular whenever `HasNoPositiveSubspace Ω`),
maximal achievable logical dimension equals the Cayley independence number
`maxPhaseCapacity F n Ω = (cayleyNoiseGraph Ω).indepNum`. -/
theorem dispersive_regime_capacity (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (Ω : Finset (Fin n → F)) :
    maxPhaseCapacity F n Ω = (cayleyNoiseGraph Ω).indepNum :=
  cor_exact_capacity_identity F n Ω

/-- **Theorem 7.1(i) — Uniform Packing Specialization (`dispersive_regime_uniform_capacity`)**:
Under uniform `t`-local phase noise, logical capacity coincides with the classical `|F|`-ary code
packing number `TauCeti.maxHammingCodeCard (Fintype.card F) n (2 * t + 1)`. -/
theorem dispersive_regime_uniform_capacity (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n t : ℕ) :
    maxUniformPhaseCapacity F n t =
      TauCeti.maxHammingCodeCard (Fintype.card F) n (2 * t + 1) :=
  maxUniformPhaseCapacity_eq_maxHammingCodeCard F n t

/-- Noise-free dispersive base case: for `Ω = {0}` (`t = 0`), `noiseDiffSet {0} = ∅` contains no
positive-dimensional subspace and `maxPhaseCapacity F n {0} = |F| ^ n`. -/
theorem dispersive_regime_singleton_witness (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    HasNoPositiveSubspace ({0} : Finset (Fin n → F)) ∧
      maxPhaseCapacity F n ({0} : Finset (Fin n → F)) = (Fintype.card F) ^ n := by
  refine ⟨?_, ?_⟩
  · rw [hasNoPositiveSubspace_def]
    intro W hr hsub
    obtain ⟨w, hwW, hw0⟩ := exists_mem_ne_zero_of_finrank_pos hr
    have hmem := hsub ⟨hwW, hw0⟩
    rw [mem_noiseDiffSet_iff] at hmem
    rcases hmem with ⟨hw_ne, ω₁, hω₁, ω₂, hω₂, rfl⟩
    simp only [Finset.mem_singleton] at hω₁ hω₂
    subst hω₁; subst hω₂
    exact hw_ne (sub_self 0)
  · rw [cor_exact_capacity_identity]
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hS⟩ := (cayleyNoiseGraph ({0} : Finset (Fin n → F))).exists_isNIndepSet_indepNum
      rw [← hS.card_eq]
      exact (Finset.card_le_univ S).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin])
    · classical
      have hind : (cayleyNoiseGraph ({0} : Finset (Fin n → F))).IsIndepSet
          ((Finset.univ : Finset (Fin n → F)) : Set (Fin n → F)) := by
        intro x _ y _ _ hadj
        rw [cayleyNoiseGraph_adj, mem_noiseDiffSet_iff] at hadj
        rcases hadj.2 with ⟨hd_ne, ω₁, hω₁, ω₂, hω₂, hd⟩
        simp only [Finset.mem_singleton] at hω₁ hω₂
        subst hω₁; subst hω₂
        exact hd_ne (by rw [← hd, sub_self])
      simpa [Fintype.card_fun, Fintype.card_fin] using hind.card_le_indepNum

/-- Nontrivial dispersive witness over fields of size `|F| > 3` (`n ≥ 1`): for `Ω = {0, e_0}`,
`noiseDiffSet Ω = {e_0, -e_0}` has at most `2 < |F| - 1` elements, so it contains no
positive-dimensional `F`-subspace (`HasNoPositiveSubspace Ω`), while `e_0 ∈ noiseDiffSet Ω`. -/
theorem dispersive_regime_pair_witness {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard : 3 < Fintype.card F) {n : ℕ} (hn : 1 ≤ n) :
    let e₀ : Fin n → F := fun i ↦ if i.val = 0 then 1 else 0
    let Ω : Finset (Fin n → F) := {0, e₀}
    e₀ ∈ noiseDiffSet Ω ∧
      HasNoPositiveSubspace Ω ∧
      maxPhaseCapacity F n Ω = (cayleyNoiseGraph Ω).indepNum := by
  intro e₀ Ω
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨0, hn⟩
    simp [e₀] at h1
  have he₀_mem : e₀ ∈ noiseDiffSet Ω := by
    rw [mem_noiseDiffSet_iff]
    exact ⟨he₀_ne, e₀, by simp [Ω], 0, by simp [Ω], sub_zero e₀⟩
  refine ⟨he₀_mem, ?_, cor_exact_capacity_identity F n Ω⟩
  rw [hasNoPositiveSubspace_def]
  intro W hr hsub
  obtain ⟨w, hwW, hw0⟩ := exists_mem_ne_zero_of_finrank_pos hr
  let U : Finset F := Finset.univ.erase 0
  have hU_mem : ∀ a ∈ U, a • w ∈ ({e₀, -e₀} : Finset (Fin n → F)) := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have hmem : a • w ∈ noiseDiffSet Ω := hsub ⟨W.smul_mem a hwW, smul_ne_zero ha0 hw0⟩
    rw [mem_noiseDiffSet_iff] at hmem
    rcases hmem with ⟨h_ne, ω₁, hω₁, ω₂, hω₂, heq⟩
    simp only [Ω, Finset.mem_insert, Finset.mem_singleton] at hω₁ hω₂
    rcases hω₁ with rfl | rfl <;> rcases hω₂ with rfl | rfl
    · exact False.elim (h_ne (by rw [← heq, sub_self]))
    · rw [zero_sub] at heq; simp [← heq]
    · rw [sub_zero] at heq; simp [← heq]
    · exact False.elim (h_ne (by rw [← heq, sub_self]))
  have hinj : Set.InjOn (fun a : F ↦ a • w) (U : Set F) :=
    fun a _ b _ hab ↦ smul_left_injective F hw0 hab
  have hcard_img : (U.image fun a : F ↦ a • w).card = U.card :=
    Finset.card_image_of_injOn hinj
  have hsub_pair : (U.image fun a : F ↦ a • w) ⊆ ({e₀, -e₀} : Finset (Fin n → F)) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    exact hU_mem a ha
  have hle2 : U.card ≤ 2 := by
    rw [← hcard_img]
    exact (Finset.card_le_card hsub_pair).trans Finset.card_le_two
  have hU_card : U.card = Fintype.card F - 1 := by
    unfold U
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  omega

/-- **Theorem 7.1(ii) — Subspace-Collapse Regime (`subspace_collapse_regime_bound`)**:
If `noiseDiffSet Ω` contains all nonzero vectors of an `F`-linear subspace
`W : Submodule F (Fin n → F)` of positive dimension `0 < Module.finrank F W`, then
`maxPhaseCapacity F n Ω ≤ (Fintype.card F) ^ (n - Module.finrank F W)`. -/
theorem subspace_collapse_regime_bound {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {Ω : Finset (Fin n → F)} (W : Submodule F (Fin n → F)) (_hr : 0 < Module.finrank F W)
    (hW : (W : Set (Fin n → F)) \ {0} ⊆ noiseDiffSet Ω) :
    maxPhaseCapacity F n Ω ≤ (Fintype.card F) ^ (n - Module.finrank F W) := by
  rw [cor_exact_capacity_identity]
  exact thm_algebraic_capacity_bound_submodule W hW

/-- Strict exponential reduction in the subspace-collapse regime: whenever `0 < Module.finrank F W`
and `(W : Set _) \ {0} ⊆ noiseDiffSet Ω` (`1 ≤ n`), `maxPhaseCapacity F n Ω < (Fintype.card F) ^ n`.
-/
theorem subspace_collapse_strict_lt_full {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {Ω : Finset (Fin n → F)} (W : Submodule F (Fin n → F)) (hr : 0 < Module.finrank F W)
    (hW : (W : Set (Fin n → F)) \ {0} ⊆ noiseDiffSet Ω) (hn : 1 ≤ n) :
    maxPhaseCapacity F n Ω < (Fintype.card F) ^ n := by
  refine (subspace_collapse_regime_bound W hr hW).trans_lt ?_
  exact Nat.pow_lt_pow_right Fintype.one_lt_card (by omega)

/-- **Theorem 7.1(iii) — Dual Harmonic Tradeoff Regime (`dual_tradeoff_regime_bound`)**:
For any dual-isolated code `IsDualIsolated C S_X S_Z` correcting `mixedErrorFamily Ω_X Ω_Z` with
nonempty `Ω_X, Ω_Z`,
`(Module.finrank ℂ C : ℝ) ≤ (Fintype.card F : ℝ) ^ n / Real.sqrt ((Ω_X.card : ℝ) * (Ω_Z.card : ℝ))`.
-/
theorem dual_tradeoff_regime_bound {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))} {S_X S_Z Ω_X Ω_Z : Finset (Fin n → F)}
    (hdual : IsDualIsolated C S_X S_Z) (hcorr : Corrects C (mixedErrorFamily Ω_X Ω_Z))
    (hΩX : Ω_X.Nonempty) (hΩZ : Ω_Z.Nonempty) :
    (Module.finrank ℂ C : ℝ) ≤
      ((Fintype.card F : ℝ) ^ n) / Real.sqrt ((Ω_X.card : ℝ) * (Ω_Z.card : ℝ)) :=
  (thm_coupled_capacity hdual hcorr hΩX hΩZ).2.2

/-- **Theorem 7.1(iii) — Asymptotic Dual Harmonic Rate Bound (`dual_tradeoff_regime_asymptotic`)**:
When `(Ω_X n)` and `(Ω_Z n)` grow exponentially with exponents `γ_X` and `γ_Z`, any family of
dual-isolated codes `C n` correcting `mixedErrorFamily (Ω_X n) (Ω_Z n)` satisfies
`limsup_{n → ∞} (log_q K_n / n) ≤ 1 - (γ_X + γ_Z) / 2`. -/
theorem dual_tradeoff_regime_asymptotic {F : Type*} [Field F] [Fintype F]
    (C : (n : ℕ) → Submodule ℂ (EuclideanSpace ℂ (Fin n → F)))
    (S_X S_Z Ω_X Ω_Z : (n : ℕ) → Finset (Fin n → F)) {γ_X γ_Z : ℝ}
    (hev : ∀ᶠ n in Filter.atTop, IsDualIsolated (C n) (S_X n) (S_Z n) ∧
      Corrects (C n) (mixedErrorFamily (Ω_X n) (Ω_Z n)) ∧ (Ω_X n).Nonempty ∧ (Ω_Z n).Nonempty)
    (htX : Filter.Tendsto (fun n : ℕ ↦ Real.logb (Fintype.card F) (Ω_X n).card / n)
      Filter.atTop (nhds γ_X))
    (htZ : Filter.Tendsto (fun n : ℕ ↦ Real.logb (Fintype.card F) (Ω_Z n).card / n)
      Filter.atTop (nhds γ_Z)) :
    Filter.limsup (fun n : ℕ ↦ Real.logb (Fintype.card F) (Module.finrank ℂ (C n)) / n)
      Filter.atTop ≤ 1 - (γ_X + γ_Z) / 2 :=
  cor_strict_dual_penalty_limsup C S_X S_Z Ω_X Ω_Z hev htX htZ

/-- **Theorem 7.1 — Master Geometric Classification of Harmonic Capacity**
(`main_quantum.tex:1429-1468`):
Unifies all three structural regimes governing biased quantum capacity over `V = Fin n → F`:
1. **Dispersive (Packing) Regime**: `maxPhaseCapacity F n Ω = (cayleyNoiseGraph Ω).indepNum` and
   `maxUniformPhaseCapacity F n t = TauCeti.maxHammingCodeCard (Fintype.card F) n (2 * t + 1)`.
2. **Subspace-Collapse Regime**: for every `W : Submodule F (Fin n → F)` with
   `0 < Module.finrank F W` and `(W : Set _) \ {0} ⊆ noiseDiffSet Ω`,
   `maxPhaseCapacity F n Ω ≤ (Fintype.card F) ^ (n - Module.finrank F W)`.
3. **Dual Harmonic Tradeoff Regime**: for every dual-isolated code `IsDualIsolated C S_X S_Z`
   correcting `mixedErrorFamily Ω_X Ω_Z` (`Ω_X, Ω_Z` nonempty),
   `(Module.finrank ℂ C : ℝ) ≤ (Fintype.card F : ℝ) ^ n / √(|Ω_X| * |Ω_Z|)`. -/
theorem geometric_classification (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    (∀ Ω : Finset (Fin n → F),
      maxPhaseCapacity F n Ω = (cayleyNoiseGraph Ω).indepNum) ∧
    (∀ t : ℕ,
      maxUniformPhaseCapacity F n t =
        TauCeti.maxHammingCodeCard (Fintype.card F) n (2 * t + 1)) ∧
    (∀ (Ω : Finset (Fin n → F)) (W : Submodule F (Fin n → F)),
      0 < Module.finrank F W →
      (W : Set (Fin n → F)) \ {0} ⊆ noiseDiffSet Ω →
      maxPhaseCapacity F n Ω ≤ (Fintype.card F) ^ (n - Module.finrank F W)) ∧
    (∀ (C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F)))
        (S_X S_Z Ω_X Ω_Z : Finset (Fin n → F)),
      IsDualIsolated C S_X S_Z →
      Corrects C (mixedErrorFamily Ω_X Ω_Z) →
      Ω_X.Nonempty → Ω_Z.Nonempty →
      (Module.finrank ℂ C : ℝ) ≤
        ((Fintype.card F : ℝ) ^ n) / Real.sqrt ((Ω_X.card : ℝ) * (Ω_Z.card : ℝ))) :=
  ⟨dispersive_regime_capacity F n,
    dispersive_regime_uniform_capacity F n,
    fun _ W hr hW ↦ subspace_collapse_regime_bound W hr hW,
    fun _ _ _ _ _ hdual hcorr hΩX hΩZ ↦ dual_tradeoff_regime_bound hdual hcorr hΩX hΩZ⟩

end Regimes

/-! ### 3. Explicit Non-Exclusivity / Regime-Overlap Witness (`main_quantum.tex:1471`, Fig. 1) -/

section OverlapWitness

/-- **Simultaneous Occurrence of Regimes (ii) and (iii)** (`main_quantum.tex:1471`, Figure 1 note
`L1509`):
On `V = Fin 3 → ZMod 2`, there exist:
* a nontrivial quantum code `C` of positive dimension `1 ≤ Module.finrank ℂ C` dual-isolated on
  explicit supports `S_X, S_Z`,
* nontrivial bit-flip and phase-flip error sets `Ω_X, Ω_Z` (`2 ≤ Ω_X.card`, `2 ≤ Ω_Z.card`), and
* a `1`-dimensional subspace `W ≤ Fin 3 → ZMod 2` with `(W : Set _) \ {0} ⊆ noiseDiffSet Ω_Z`,
such that `C` simultaneously satisfies exact mixed Pauli correction
`Corrects C (mixedErrorFamily Ω_X Ω_Z)`, the Regime (ii) subspace-collapse bound
`maxPhaseCapacity (ZMod 2) 3 Ω_Z ≤ 2 ^ (3 - 1) = 4`, and the Regime (iii) dual harmonic tradeoff
`(Module.finrank ℂ C : ℝ) ≤ 8 / √(Ω_X.card * Ω_Z.card)`. -/
theorem regimes_two_and_three_overlap_witness :
    ∃ (C : Submodule ℂ (EuclideanSpace ℂ (Fin 3 → ZMod 2)))
      (S_X S_Z Ω_X Ω_Z : Finset (Fin 3 → ZMod 2))
      (W : Submodule (ZMod 2) (Fin 3 → ZMod 2)),
      1 ≤ Module.finrank ℂ C ∧
      2 ≤ Ω_X.card ∧
      2 ≤ Ω_Z.card ∧
      Module.finrank (ZMod 2) W = 1 ∧
      (W : Set (Fin 3 → ZMod 2)) \ {0} ⊆ noiseDiffSet Ω_Z ∧
      IsDualIsolated C S_X S_Z ∧
      Corrects C (mixedErrorFamily Ω_X Ω_Z) ∧
      maxPhaseCapacity (ZMod 2) 3 Ω_Z ≤ 4 ∧
      (Module.finrank ℂ C : ℝ) ≤
        8 / Real.sqrt ((Ω_X.card : ℝ) * (Ω_Z.card : ℝ)) := by
  let e₀ : Fin 3 → ZMod 2 := ![1, 0, 0]
  let e₂ : Fin 3 → ZMod 2 := ![0, 0, 1]
  let S_X : Finset (Fin 3 → ZMod 2) := {0, e₀}
  let S_Z : Finset (Fin 3 → ZMod 2) := {0, ![0, 1, 0], e₂, ![0, 1, 1]}
  let Ω_X : Finset (Fin 3 → ZMod 2) := {0, e₂}
  let Ω_Z : Finset (Fin 3 → ZMod 2) := {0, e₀}
  let ψ : EuclideanSpace ℂ (Fin 3 → ZMod 2) := compKet (0 : Fin 3 → ZMod 2) + compKet e₀
  let C : Submodule ℂ (EuclideanSpace ℂ (Fin 3 → ZMod 2)) := Submodule.span ℂ {ψ}
  let W : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {e₀}
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by have := congrFun h 0; revert this; decide
  have he₂_ne : e₂ ≠ 0 := fun h ↦ by have := congrFun h 2; revert this; decide
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun u : EuclideanSpace ℂ (Fin 3 → ZMod 2) ↦ u 0) h0
    have he₀_0 : (0 : Fin 3 → ZMod 2) ≠ e₀ := he₀_ne.symm
    simp only [ψ, PiLp.add_apply, PiLp.zero_apply, compKet_apply, ↓reduceIte, he₀_0,
      add_zero] at hcoord
    exact one_ne_zero hcoord
  have hC_rk : 1 ≤ Module.finrank ℂ C := by
    rw [finrank_span_singleton hψ_ne]
  have hΩX_card : Ω_X.card = 2 := by
    change ({0, e₂} : Finset (Fin 3 → ZMod 2)).card = 2
    rw [Finset.card_pair he₂_ne.symm]
  have hΩZ_card : Ω_Z.card = 2 := by
    change ({0, e₀} : Finset (Fin 3 → ZMod 2)).card = 2
    rw [Finset.card_pair he₀_ne.symm]
  have hW_rk : Module.finrank (ZMod 2) W = 1 :=
    finrank_span_singleton (K := ZMod 2) he₀_ne
  have hW_sub : (W : Set (Fin 3 → ZMod 2)) \ {0} ⊆ noiseDiffSet Ω_Z := by
    rintro x ⟨hxW, hx0⟩
    change x ∈ W at hxW
    rw [Submodule.mem_span_singleton] at hxW
    rcases hxW with ⟨c, rfl⟩
    have hc1 : c = 1 := by
      by_contra hc1
      have hc0 : c = 0 := by revert c hc1; decide
      exact hx0 (by simp [hc0])
    rw [hc1, one_smul, mem_noiseDiffSet_iff]
    exact ⟨he₀_ne, e₀, by simp [Ω_Z], 0, by simp [Ω_Z], sub_zero e₀⟩
  have hdual : IsDualIsolated C S_X S_Z := by
    rw [isDualIsolated_def]
    refine ⟨Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
    · rintro _ rfl
      exact Submodule.add_mem _ (compKet_mem_compSupportCode (by simp [S_X]))
        (compKet_mem_compSupportCode (by simp [S_X]))
    · rintro _ rfl
      have hexp := fourierBasis.sum_repr ψ
      rw [← hexp]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      by_cases hs : s ∈ S_Z
      · rw [fourierBasis_apply]
        exact Submodule.smul_mem _ _ (fourierVec_mem_fourierSupportCode hs)
      · have hs0 : s 0 = 1 := by
          revert s hs
          decide
        have hin : (fourierBasis.repr ψ) s = 0 := by
          rw [OrthonormalBasis.repr_apply_apply, fourierBasis_apply]
          simp only [ψ, inner_add_right]
          have h0_in : ⟪fourierVec s, compKet (0 : Fin 3 → ZMod 2)⟫_ℂ =
              star (fourierVec s 0) := by
            rw [← inner_conj_symm, inner_compKet_left, starRingEnd_apply]
          have h1_in : ⟪fourierVec s, compKet e₀⟫_ℂ =
              star (fourierVec s e₀) := by
            rw [← inner_conj_symm, inner_compKet_left, starRingEnd_apply]
          rw [h0_in, h1_in, fourierVec_apply, fourierVec_apply, dotProduct_zero,
            AddChar.map_zero_eq_one, mul_one]
          have hdot : s ⬝ᵥ e₀ = 1 := by
            simp [Fin.sum_univ_three, dotProduct, e₀, hs0]
          have hne10 : (1 : ZMod 2) ≠ 0 := by decide
          rw [hdot, traceChar_zmod_two, ite_eq_right_iff.mpr fun h ↦ absurd h hne10,
            mul_neg_one, star_neg, add_neg_cancel]
        rw [hin, zero_smul]
        exact Submodule.zero_mem _
  have hsepX : ((S_X : Set (Fin 3 → ZMod 2)) - (S_X : Set (Fin 3 → ZMod 2))) ∩
      ((Ω_X : Set (Fin 3 → ZMod 2)) - (Ω_X : Set (Fin 3 → ZMod 2))) ⊆ {0} := by
    rintro d ⟨⟨s₁, hs₁, s₂, hs₂, rfl⟩, ⟨ω₁, hω₁, ω₂, hω₂, hd⟩⟩
    rw [Set.mem_singleton_iff]
    revert s₁ s₂ ω₁ ω₂ hs₁ hs₂ hω₁ hω₂ hd
    decide
  have hsepZ : ((S_Z : Set (Fin 3 → ZMod 2)) - (S_Z : Set (Fin 3 → ZMod 2))) ∩
      ((Ω_Z : Set (Fin 3 → ZMod 2)) - (Ω_Z : Set (Fin 3 → ZMod 2))) ⊆ {0} := by
    rintro d ⟨⟨s₁, hs₁, s₂, hs₂, rfl⟩, ⟨ω₁, hω₁, ω₂, hω₂, hd⟩⟩
    rw [Set.mem_singleton_iff]
    revert s₁ s₂ ω₁ ω₂ hs₁ hs₂ hω₁ hω₂ hd
    decide
  have hcorr : Corrects C (mixedErrorFamily Ω_X Ω_Z) := thm_dual_isolation hdual hsepX hsepZ
  have hcap_le : maxPhaseCapacity (ZMod 2) 3 Ω_Z ≤ 4 := by
    have hle := subspace_collapse_regime_bound W (by omega) hW_sub
    simpa [hW_rk, ZMod.card 2] using hle
  have hdual_le : (Module.finrank ℂ C : ℝ) ≤
      8 / Real.sqrt ((Ω_X.card : ℝ) * (Ω_Z.card : ℝ)) := by
    have hΩX_ne : Ω_X.Nonempty := ⟨0, by simp [Ω_X]⟩
    have hΩZ_ne : Ω_Z.Nonempty := ⟨0, by simp [Ω_Z]⟩
    have hle := dual_tradeoff_regime_bound hdual hcorr hΩX_ne hΩZ_ne
    rw [ZMod.card 2, show ((2 : ℕ) : ℝ) ^ 3 = 8 by norm_num] at hle
    exact hle
  exact ⟨C, S_X, S_Z, Ω_X, Ω_Z, W, hC_rk, by omega, by omega, hW_rk, hW_sub, hdual, hcorr,
    hcap_le, hdual_le⟩

end OverlapWitness

end Papers.arxiv_2603_22336

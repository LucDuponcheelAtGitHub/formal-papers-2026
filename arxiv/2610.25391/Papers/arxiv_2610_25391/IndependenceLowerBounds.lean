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

public import Papers.arxiv_2610_25391.ColoringCore
public import Papers.arxiv_2610_25391.CouplingSpectral
public import Papers.arxiv_2610_25391.DecoratedPathGraph
public import Papers.arxiv_2610_25391.RandomGraphDefs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_25391.DecoratedPathMoment
import Papers.arxiv_2610_25391.HighDegOccupancy
import Papers.arxiv_2610_25391.LocalTID
import Papers.arxiv_2610_25391.LocalTIDScales
import Papers.arxiv_2610_25391.RandomGraphLocality

/-!
# Spectral Independence Constant and Logarithmic Lower Bounds

Defines the spectral independence constant `spectralIndep` (`SI(μ)`), establishes its basic
properties (including `spectralIndep μ ≤ 2 * couplingIndep μ`), proves deterministic linear-in-`k`
lower bounds on both `couplingIndep` and `spectralIndep` for any `q`-colorable graph containing
an isolated decorated path `H_k`, and deduces the high-probability `Ω_{d,q}(ln n)` lower bounds
for sparse Erdős–Rényi random graphs `G(n, d/n)` (`arXiv:2610.25391v2`,
`prop:independence-lower-bounds`).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.spectralIndep`, `Papers.arxiv_2610_25391.spectralIndep_def`,
  `Papers.arxiv_2610_25391.spectralIndep_nonneg`,
  `Papers.arxiv_2610_25391.le_spectralIndep_of_mem_spectrum`,
  `Papers.arxiv_2610_25391.couplingIndep_nonneg`,
  `Papers.arxiv_2610_25391.le_couplingIndep_of_wassersteinOne`,
  `Papers.arxiv_2610_25391.spectralIndep_le_two_mul_couplingIndep`.
* `Papers.arxiv_2610_25391.sub_one_le_spectralIndep_of_isIsolatedDecoratedPath`,
  `Papers.arxiv_2610_25391.le_couplingIndep_of_isIsolatedDecoratedPath`.
* `Papers.arxiv_2610_25391.independence_lower_bounds`.

## Source correspondence

`section/coupling-independence.tex`, lines 1463–1583
(`prop:independence-lower-bounds`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped BigOperators ENNReal Finset Matrix ProbabilityTheory Topology

/-! ### 1. Spectral and Coupling Independence Constants -/

section SpectralIndepAPI

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Spectral independence constant `SI(μ)`, the infimum of `γ ≥ 0` for which `μ` is
`γ`-spectrally independent. -/
noncomputable def spectralIndep (μ : (V → Fin q) → ℝ) : ℝ :=
  sInf {γ : ℝ | 0 ≤ γ ∧ IsSpectrallyIndependent μ γ}

lemma spectralIndep_def (μ : (V → Fin q) → ℝ) :
    spectralIndep μ = sInf {γ : ℝ | 0 ≤ γ ∧ IsSpectrallyIndependent μ γ} := by rfl

/-- The spectral independence constant is always nonnegative. -/
theorem spectralIndep_nonneg (μ : (V → Fin q) → ℝ) : 0 ≤ spectralIndep μ := by
  rw [spectralIndep_def]
  exact Real.sInf_nonneg fun _ hγ ↦ hγ.1

/-- The coupling independence constant is always nonnegative. -/
theorem couplingIndep_nonneg (μ : (V → Fin q) → ℝ) : 0 ≤ couplingIndep μ := by
  rw [couplingIndep_def]
  exact Real.sInf_nonneg fun _ hC ↦ hC.1

private lemma exists_isSpectrallyIndependent (μ : (V → Fin q) → ℝ) :
    ∃ γ : ℝ, 0 ≤ γ ∧ IsSpectrallyIndependent μ γ := by
  let rowSum (Λ : Finset V) (τ : Λ → Fin q) (a : ↥(activePairs μ Λ τ)) : ℝ :=
    ∑ b : ↥(activePairs μ Λ τ), |influenceMatrix μ Λ τ a b|
  let M : ℝ := ∑ Λ : Finset V, ∑ τ : Λ → Fin q, ∑ a : ↥(activePairs μ Λ τ), rowSum Λ τ a
  have hrow_nn (Λ : Finset V) (τ : Λ → Fin q) (a : ↥(activePairs μ Λ τ)) : 0 ≤ rowSum Λ τ a :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨M, Finset.sum_nonneg fun Λ _ ↦ Finset.sum_nonneg fun τ _ ↦
    Finset.sum_nonneg fun a _ ↦ hrow_nn Λ τ a, ?_⟩
  intro Λ τ _ r hr
  obtain ⟨z, hz0, hz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hr
  have hne : (Finset.univ : Finset ↥(activePairs μ Λ τ)).Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    exact hz0 (funext fun a ↦ absurd (Finset.mem_univ a) (hE ▸ Finset.notMem_empty a))
  obtain ⟨a, _, ha_max⟩ := Finset.exists_mem_eq_sup' hne (fun p : ↥(activePairs μ Λ τ) ↦ |z p|)
  set K := |z a|
  have hK_ge (b : ↥(activePairs μ Λ τ)) : |z b| ≤ K :=
    ha_max.symm ▸ Finset.le_sup' (fun p : ↥(activePairs μ Λ τ) ↦ |z p|) (Finset.mem_univ b)
  have hK_pos : 0 < K := by
    by_contra hK0
    push Not at hK0
    exact hz0 (funext fun b ↦
      abs_eq_zero.mp (le_antisymm ((hK_ge b).trans hK0) (abs_nonneg _)))
  have hrow : |r| ≤ rowSum Λ τ a := by
    have h1 : |r| * K = |(influenceMatrix μ Λ τ *ᵥ z) a| := by
      rw [hz, Pi.smul_apply, smul_eq_mul, abs_mul]
    have h2 : |(influenceMatrix μ Λ τ *ᵥ z) a| ≤ rowSum Λ τ a * K := by
      calc |(influenceMatrix μ Λ τ *ᵥ z) a|
          ≤ ∑ b, |influenceMatrix μ Λ τ a b * z b| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ b, |influenceMatrix μ Λ τ a b| * |z b| :=
            Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
        _ ≤ ∑ b, |influenceMatrix μ Λ τ a b| * K :=
            Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hK_ge b) (abs_nonneg _)
        _ = rowSum Λ τ a * K := (Finset.sum_mul ..).symm
    exact le_of_mul_le_mul_right (h1 ▸ h2) hK_pos
  have hle1 : rowSum Λ τ a ≤ ∑ a' : ↥(activePairs μ Λ τ), rowSum Λ τ a' :=
    Finset.single_le_sum (f := rowSum Λ τ) (fun a' _ ↦ hrow_nn Λ τ a') (Finset.mem_univ a)
  have hle2 : ∑ a' : ↥(activePairs μ Λ τ), rowSum Λ τ a' ≤
      ∑ τ' : Λ → Fin q, ∑ a' : ↥(activePairs μ Λ τ'), rowSum Λ τ' a' :=
    Finset.single_le_sum (f := fun τ' : Λ → Fin q ↦ ∑ a' : ↥(activePairs μ Λ τ'), rowSum Λ τ' a')
      (fun τ' _ ↦ Finset.sum_nonneg fun a' _ ↦ hrow_nn Λ τ' a') (Finset.mem_univ τ)
  have hle3 : ∑ τ' : Λ → Fin q, ∑ a' : ↥(activePairs μ Λ τ'), rowSum Λ τ' a' ≤ M :=
    Finset.single_le_sum
      (f := fun Λ' : Finset V ↦ ∑ τ' : Λ' → Fin q, ∑ a' : ↥(activePairs μ Λ' τ'), rowSum Λ' τ' a')
      (fun Λ' _ ↦ Finset.sum_nonneg fun τ' _ ↦ Finset.sum_nonneg fun a' _ ↦ hrow_nn Λ' τ' a')
      (Finset.mem_univ Λ)
  exact (le_abs_self r).trans (hrow.trans (hle1.trans (hle2.trans hle3)))

private lemma exists_isCouplingIndependent {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) :
    ∃ C : ℝ, 0 ≤ C ∧ IsCouplingIndependent μ C := by
  refine ⟨(Fintype.card V : ℝ), Nat.cast_nonneg _, ?_⟩
  intro Λ σ τ hσ hτ _
  set ν₁ := condSpinDist μ Λ σ
  set ν₂ := condSpinDist μ Λ τ
  have hν₁ : IsProbDist ν₁ := isProbDist_condSpinDist hμ hσ
  have hν₂ : IsProbDist ν₂ := isProbDist_condSpinDist hμ hτ
  let γ : (V → Fin q) × (V → Fin q) → ℝ := fun p ↦ ν₁ p.1 * ν₂ p.2
  have hγ : IsCoupling ν₁ ν₂ γ :=
    ⟨fun p ↦ mul_nonneg (hν₁.nonneg p.1) (hν₂.nonneg p.2),
     fun x ↦ by dsimp only [γ]; rw [← Finset.mul_sum, hν₂.sum_eq_one, mul_one],
     fun y ↦ by dsimp only [γ]; rw [← Finset.sum_mul, hν₁.sum_eq_one, one_mul]⟩
  have hbdd : BddBelow {r : ℝ | ∃ γ', IsCoupling ν₁ ν₂ γ' ∧
      r = ∑ p : (V → Fin q) × (V → Fin q), γ' p * (hammingDist p.1 p.2 : ℝ)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨γ', hγ', rfl⟩
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hγ'.1 p) (Nat.cast_nonneg _)
  rw [wassersteinOne_def]
  refine (csInf_le hbdd ⟨γ, hγ, rfl⟩).trans ?_
  calc ∑ p : (V → Fin q) × (V → Fin q), γ p * (hammingDist p.1 p.2 : ℝ)
      ≤ ∑ p : (V → Fin q) × (V → Fin q), γ p * (Fintype.card V : ℝ) := by
        refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (hγ.1 p)
        exact_mod_cast (Finset.card_filter_le Finset.univ (fun v : V ↦ p.1 v ≠ p.2 v)).trans_eq
          Finset.card_univ
    _ = (∑ p : (V → Fin q) × (V → Fin q), γ p) * (Fintype.card V : ℝ) :=
        (Finset.sum_mul ..).symm
    _ = (Fintype.card V : ℝ) := by
        rw [Fintype.sum_prod_type]
        simp_rw [hγ.2.1, hν₁.sum_eq_one, one_mul]

/-- Any real eigenvalue of `influenceMatrix μ Λ τ` at a feasible pinning `(Λ, τ)` lower-bounds
`spectralIndep μ`. -/
theorem le_spectralIndep_of_mem_spectrum {μ : (V → Fin q) → ℝ} {Λ : Finset V} {τ : Λ → Fin q}
    (hτ : 0 < pinMass μ Λ τ) {r : ℝ} (hr : r ∈ spectrum ℝ (influenceMatrix μ Λ τ)) :
    r ≤ spectralIndep μ := by
  rw [spectralIndep_def]
  exact le_csInf (exists_isSpectrallyIndependent μ) fun _ hγ ↦ hγ.2 Λ τ hτ r hr

/-- Any Wasserstein-1 distance between feasible pinnings differing at one coordinate lower-bounds
`couplingIndep μ`. -/
theorem le_couplingIndep_of_wassersteinOne {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    {Λ : Finset V} {σ τ : Λ → Fin q}
    (hσ : 0 < pinMass μ Λ σ) (hτ : 0 < pinMass μ Λ τ)
    (hdiff : (Finset.univ.filter (fun v : Λ ↦ σ v ≠ τ v)).card = 1) :
    wassersteinOne (condSpinDist μ Λ σ) (condSpinDist μ Λ τ) ≤ couplingIndep μ := by
  rw [couplingIndep_def]
  exact le_csInf (exists_isCouplingIndependent hμ) fun _ hC ↦ hC.2 Λ σ τ hσ hτ hdiff

/-- Spectral independence is bounded by twice the coupling independence constant. -/
theorem spectralIndep_le_two_mul_couplingIndep {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) :
    spectralIndep μ ≤ 2 * couplingIndep μ := by
  have hhalf : spectralIndep μ / 2 ≤ couplingIndep μ := by
    rw [couplingIndep_def]
    refine le_csInf (exists_isCouplingIndependent hμ) fun C hC ↦ ?_
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, spectralIndep_def]
    exact csInf_le ⟨0, fun _ hγ ↦ hγ.1⟩
      ⟨by linarith [hC.1], isSpectrallyIndependent_of_isCouplingIndependent hμ hC.1 hC.2⟩
  linarith

end SpectralIndepAPI

/-! ### 2. Deterministic Lower Bounds on Isolated Decorated Paths -/

section DeterministicLowerBound

private lemma tvDistVec_dirac_ne {q : ℕ} {a b : Fin q} (hab : a ≠ b) :
    tvDistVec (fun c : Fin q ↦ if a = c then (1 : ℝ) else 0)
      (fun c : Fin q ↦ if b = c then (1 : ℝ) else 0) = 1 := by
  rw [tvDistVec_apply]
  have hsum : ∑ c : Fin q, |(if a = c then (1 : ℝ) else 0) - (if b = c then 1 else 0)| = 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ hb_mem]
    have hrest : ∑ c ∈ (Finset.univ.erase a).erase b,
        |(if a = c then (1 : ℝ) else 0) - (if b = c then 1 else 0)| = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
        have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        simp [hca.symm, hcb.symm]
    rw [hrest, add_zero]
    have h1 : |(if a = a then (1 : ℝ) else 0) - (if b = a then 1 else 0)| = 1 := by
      simp [hab.symm]
    have h2 : |(if a = b then (1 : ℝ) else 0) - (if b = b then 1 else 0)| = 1 := by
      simp [hab]
    linarith
  rw [hsum]; norm_num

private lemma isolated_decorated_path_two_colorings {n k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hcol : G.Colorable q)
    {c : DecoratedPathCand n k q} (hc : IsIsolatedDecoratedPath G c) :
    let c₀ : Fin q := ⟨0, by omega⟩
    let c₁ : Fin q := ⟨1, by omega⟩
    let altColor : Bool → Fin k → Fin q := fun b i ↦ if (i.1 % 2 == 0) = b then c₀ else c₁
    let Λ : Finset (Fin n) := c.spineSetᶜ
    ∃ (τ : Λ → Fin q) (σ : Bool → Fin n → Fin q),
      (∀ b i, σ b (c.spine i) = altColor b i) ∧
      (∀ b, ∀ v : Λ, σ b v.1 = τ v) ∧
      (∀ x : Fin n → Fin q,
        (x ∈ properListColorings G (fun _ ↦ Finset.univ) ∧ ∀ v : Λ, x v.1 = τ v) ↔
          x = σ true ∨ x = σ false) := by
  classical
  obtain ⟨φ⟩ := hcol
  let c₀ : Fin q := ⟨0, by omega⟩
  let c₁ : Fin q := ⟨1, by omega⟩
  have hc01 : c₀ ≠ c₁ := by intro h; exact absurd (congrArg Fin.val h) (by norm_num)
  let altColor : Bool → Fin k → Fin q := fun b i ↦ if (i.1 % 2 == 0) = b then c₀ else c₁
  let other : Finset (Fin q) := Finset.univ \ {c₀, c₁}
  have hother_card : other.card = q - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hc01]
  have heq_card (i : Fin k) : Fintype.card ↥(c.leaves i) = Fintype.card ↥other := by
    rw [Fintype.card_coe, Fintype.card_coe, c.leaves_card i, hother_card]
  let e : (i : Fin k) → ↥(c.leaves i) ≃ ↥other := fun i ↦ Fintype.equivOfCardEq (heq_card i)
  let base (v : Fin n) : Fin q :=
    if h : ∃ i : Fin k, v ∈ c.leaves i then (e (Classical.choose h) ⟨v, Classical.choose_spec h⟩).1
    else φ v
  have hbase_leaf (i : Fin k) {l : Fin n} (hl : l ∈ c.leaves i) : base l = (e i ⟨l, hl⟩).1 := by
    have hex : ∃ j : Fin k, l ∈ c.leaves j := ⟨i, hl⟩
    have hch : Classical.choose hex = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (c.leaves_disjoint hne) (Classical.choose_spec hex) hl
    dsimp only [base]; rw [dite_eq_left hex]; cases hch; rfl
  have hbase_out {v : Fin n} (hv : v ∉ c.verts) : base v = φ v := by
    have hno : ¬ ∃ i : Fin k, v ∈ c.leaves i := fun ⟨i, hi⟩ ↦ hv (c.leaf_mem_verts hi)
    simp [base, hno]
  let Λ : Finset (Fin n) := c.spineSetᶜ
  let τ : Λ → Fin q := fun v ↦ base v.1
  let σ (b : Bool) (v : Fin n) : Fin q :=
    if hv : ∃ i : Fin k, c.spine i = v then altColor b (Classical.choose hv) else base v
  have hσ_spine (b : Bool) (i : Fin k) : σ b (c.spine i) = altColor b i := by
    have hex : ∃ j : Fin k, c.spine j = c.spine i := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := c.spine_inj (Classical.choose_spec hex)
    dsimp only [σ]; rw [dite_eq_left hex, hch]
  have hσ_pin (b : Bool) (v : Λ) : σ b v.1 = τ v := by
    have hnot : ¬ ∃ i : Fin k, c.spine i = v.1 := by
      rw [← c.mem_spineSet]; exact Finset.mem_compl.mp v.2
    simp [σ, τ, hnot]
  have halt_mem (b : Bool) (i : Fin k) : altColor b i = c₀ ∨ altColor b i = c₁ := by
    dsimp only [altColor]; split_ifs <;> simp
  have halt_ne_succ (b : Bool) (i : Fin k) (hi : i.1 + 1 < k) :
      altColor b i ≠ altColor b ⟨i.1 + 1, hi⟩ := by
    dsimp only [altColor]
    have hmod : ((i.1 + 1) % 2 == 0) ≠ (i.1 % 2 == 0) := by
      cases Nat.mod_two_eq_zero_or_one i.1 with
      | inl h0 => simp [Nat.add_mod, h0]
      | inr h1 => simp [Nat.add_mod, h1]
    by_cases h1 : (i.1 % 2 == 0) = b
    · have h2 : ¬ (((i.1 + 1) % 2 == 0) = b) := fun h ↦ hmod (h.trans h1.symm)
      simp [h1, h2, hc01]
    · have h2 : ((i.1 + 1) % 2 == 0) = b := by
        cases hbi : (i.1 % 2 == 0) <;> cases hbi' : ((i.1 + 1) % 2 == 0) <;> cases b <;>
          simp_all
      simp [h1, h2, hc01.symm]
  have halt_ne_leaf (b : Bool) (i : Fin k) {l : Fin n} (hl : l ∈ c.leaves i) :
      altColor b i ≠ base l := by
    rw [hbase_leaf i hl]
    have hnot01 := (Finset.mem_sdiff.mp (e i ⟨l, hl⟩).2).2
    rcases halt_mem b i with h0 | h1 <;> intro heq
    · exact hnot01 (Finset.mem_insert.mpr (Or.inl (h0 ▸ heq.symm)))
    · exact hnot01 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (h1 ▸ heq.symm))))
  have hc_le : c.graph ≤ G := ((isIsolatedDecoratedPath_iff G c).mp hc).1
  have hσ_proper (b : Bool) : σ b ∈ properListColorings G (fun _ ↦ Finset.univ) := by
    rw [mem_properListColorings, isProperListColoring_iff]
    refine ⟨fun _ ↦ Finset.mem_univ _, fun u v hadj ↦ ?_⟩
    by_cases huv : u ∈ c.verts ∨ v ∈ c.verts
    · rcases (c.graph_adj_iff u v).mp ((adj_iff_of_mem_verts hc huv).mp hadj) with
        ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, hl⟩ | ⟨rfl, hl⟩⟩
      · rw [hσ_spine, hσ_spine]; exact halt_ne_succ b i hi
      · rw [hσ_spine, hσ_spine]; exact (halt_ne_succ b i hi).symm
      · have hnot : v ∉ c.spineSet := by
          rw [c.spineSet_def]; exact Finset.disjoint_left.mp (c.disjoint_leaves_spine i) hl
        rw [hσ_spine, hσ_pin b ⟨v, Finset.mem_compl.mpr hnot⟩]; exact halt_ne_leaf b i hl
      · have hnot : u ∉ c.spineSet := by
          rw [c.spineSet_def]; exact Finset.disjoint_left.mp (c.disjoint_leaves_spine i) hl
        rw [hσ_spine, hσ_pin b ⟨u, Finset.mem_compl.mpr hnot⟩]; exact (halt_ne_leaf b i hl).symm
    · push Not at huv
      have hu_ns : u ∉ c.spineSet := fun hu ↦ huv.1 (by
        obtain ⟨i, rfl⟩ := c.mem_spineSet.mp hu; exact c.spine_mem_verts i)
      have hv_ns : v ∉ c.spineSet := fun hv ↦ huv.2 (by
        obtain ⟨i, rfl⟩ := c.mem_spineSet.mp hv; exact c.spine_mem_verts i)
      rw [hσ_pin b ⟨u, Finset.mem_compl.mpr hu_ns⟩, hσ_pin b ⟨v, Finset.mem_compl.mpr hv_ns⟩]
      change base u ≠ base v
      rw [hbase_out huv.1, hbase_out huv.2]
      exact φ.valid hadj
  refine ⟨τ, σ, hσ_spine, hσ_pin, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hx_prop, hx_pin⟩
    rw [mem_properListColorings, isProperListColoring_iff] at hx_prop
    have hspine_col (i : Fin k) : x (c.spine i) = c₀ ∨ x (c.spine i) = c₁ := by
      by_contra hnot; push Not at hnot
      have hmem : x (c.spine i) ∈ other := by simp [other, hnot.1, hnot.2]
      let l := (e i).symm ⟨x (c.spine i), hmem⟩
      have hl_not : l.1 ∉ c.spineSet := by
        rw [c.spineSet_def]; exact Finset.disjoint_left.mp (c.disjoint_leaves_spine i) l.2
      have hxl : x l.1 = x (c.spine i) := by
        calc x l.1 = τ ⟨l.1, Finset.mem_compl.mpr hl_not⟩ :=
              hx_pin ⟨l.1, Finset.mem_compl.mpr hl_not⟩
          _ = (e i l).1 := hbase_leaf i l.2
          _ = x (c.spine i) := by simp [l]
      exact hx_prop.2 (c.spine i) l.1 (hc_le (c.graph_adj_spine_leaf i l.2)) hxl.symm
    let b : Bool := decide (x (c.spine ⟨0, hk⟩) = c₀)
    have hspine_eq : ∀ j : ℕ, (hj : j < k) → x (c.spine ⟨j, hj⟩) = altColor b ⟨j, hj⟩ := by
      intro j
      induction j with
      | zero =>
        intro hj
        rcases hspine_col ⟨0, hk⟩ with h0 | h1
        · simp [b, altColor, h0]
        · simp [b, altColor, h1]
      | succ j ih =>
        intro hj
        have hj' : j < k := by omega
        have hne : x (c.spine ⟨j + 1, hj⟩) ≠ altColor b ⟨j, hj'⟩ :=
          (ih hj') ▸ (hx_prop.2 _ _ (hc_le (c.graph_adj_spine_succ j hj))).symm
        have hne_alt : altColor b ⟨j + 1, hj⟩ ≠ altColor b ⟨j, hj'⟩ :=
          (halt_ne_succ b ⟨j, hj'⟩ hj).symm
        rcases hspine_col ⟨j + 1, hj⟩ with hx0 | hx1 <;>
          rcases halt_mem b ⟨j + 1, hj⟩ with ha0 | ha1 <;>
          rcases halt_mem b ⟨j, hj'⟩ with hp0 | hp1 <;>
          simp_all
    have hxeq : x = σ b := by
      funext v
      by_cases hv : v ∈ c.spineSet
      · obtain ⟨i, rfl⟩ := c.mem_spineSet.mp hv
        rw [hσ_spine b i]; exact hspine_eq i.1 i.2
      · rw [hx_pin ⟨v, Finset.mem_compl.mpr hv⟩, hσ_pin b ⟨v, Finset.mem_compl.mpr hv⟩]
    cases hb : b
    · exact Or.inr (hb ▸ hxeq)
    · exact Or.inl (hb ▸ hxeq)
  · rintro (rfl | rfl)
    · exact ⟨hσ_proper true, hσ_pin true⟩
    · exact ⟨hσ_proper false, hσ_pin false⟩

private lemma spectralIndep_and_couplingIndep_of_isIsolatedDecoratedPath {n k q : ℕ}
    (hk : 1 ≤ k) (hq : 2 ≤ q) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hcol : G.Colorable q) {c : DecoratedPathCand n k q}
    (hc : IsIsolatedDecoratedPath G c) :
    let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
    (k : ℝ) - 1 ≤ spectralIndep μ ∧ (k : ℝ) ≤ couplingIndep μ := by
  classical
  set L : Fin n → Finset (Fin q) := fun _ ↦ Finset.univ
  set μ := uniformListColoringDist G L
  let c₀ : Fin q := ⟨0, by omega⟩
  let c₁ : Fin q := ⟨1, by omega⟩
  have hc01 : c₀ ≠ c₁ := by intro h; exact absurd (congrArg Fin.val h) (by norm_num)
  let altColor : Bool → Fin k → Fin q := fun b i ↦ if (i.1 % 2 == 0) = b then c₀ else c₁
  have halt_ne (i : Fin k) : altColor true i ≠ altColor false i := by
    dsimp only [altColor]; cases h : (i.1 % 2 == 0) <;> simp [hc01, hc01.symm]
  let Λ : Finset (Fin n) := c.spineSetᶜ
  obtain ⟨τ, σ, hσ_spine', hσ_pin, hchar⟩ :=
    isolated_decorated_path_two_colorings hk hq hcol hc
  have hσ_spine (b : Bool) (i : Fin k) : σ b (c.spine i) = altColor b i := hσ_spine' b i
  have hσ_ne : σ true ≠ σ false := by
    intro h
    have h0 := congrArg (fun f ↦ f (c.spine ⟨0, hk⟩)) h
    rw [hσ_spine, hσ_spine] at h0; exact halt_ne ⟨0, hk⟩ h0
  have hΩ_ne : (properListColorings G L).Nonempty :=
    ⟨σ true, ((hchar (σ true)).mpr (Or.inl rfl)).1⟩
  have hμ : IsProbDist μ :=
    ⟨fun x ↦ uniformListColoringDist_nonneg G L x, sum_uniformListColoringDist hΩ_ne⟩
  have hΩ_pos : 0 < ((properListColorings G L).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ_ne)
  set N : ℝ := ((properListColorings G L).card : ℝ)
  constructor
  · have hpinMass : pinMass μ Λ τ = 2 * N⁻¹ := by
      rw [pinMass_def, Finset.sum_filter]
      have hterm (x : Fin n → Fin q) :
          (if ∀ v : Λ, x v.1 = τ v then μ x else 0) =
            (if x = σ true then N⁻¹ else 0) + (if x = σ false then N⁻¹ else 0) := by
        by_cases hx : x = σ true ∨ x = σ false
        · have hmem := (hchar x).mpr hx
          have hμx : μ x = N⁻¹ := uniformListColoringDist_of_mem hmem.1
          rcases hx with rfl | rfl <;> simp [hmem.2, hμx, hσ_ne, hσ_ne.symm]
        · push Not at hx
          by_cases hp : ∀ v : Λ, x v.1 = τ v
          · have hnot : x ∉ properListColorings G L := fun hm ↦ by
              rcases (hchar x).mp ⟨hm, hp⟩ with rfl | rfl <;> simp at hx
            rw [ite_eq_left hp, ite_eq_right hx.1, ite_eq_right hx.2, add_zero]
            exact uniformListColoringDist_of_notMem hnot
          · rw [ite_eq_right hp, ite_eq_right hx.1, ite_eq_right hx.2, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hτ_pos : 0 < pinMass μ Λ τ := by rw [hpinMass]; positivity
    set ν := condSpinDist μ Λ τ
    have hν_eq (x : Fin n → Fin q) :
        ν x = (if x = σ true then (1 / 2 : ℝ) else 0) + (if x = σ false then 1 / 2 else 0) := by
      rw [show ν x = condSpinDist μ Λ τ x from rfl, condSpinDist_def]; dsimp only
      by_cases hx : x = σ true ∨ x = σ false
      · have hmem := (hchar x).mpr hx
        have hμx : μ x = N⁻¹ := uniformListColoringDist_of_mem hmem.1
        rw [ite_eq_left hmem.2, hμx, hpinMass]
        have hdiv : N⁻¹ / (2 * N⁻¹) = 1 / 2 := by field_simp [hΩ_pos.ne']
        rcases hx with rfl | rfl <;> simp [hdiv, hσ_ne, hσ_ne.symm]
      · push Not at hx
        by_cases hp : ∀ v : Λ, x v.1 = τ v
        · have hnot : x ∉ properListColorings G L := fun hm ↦ by
            rcases (hchar x).mp ⟨hm, hp⟩ with rfl | rfl <;> simp at hx
          have hμ0 : μ x = 0 := uniformListColoringDist_of_notMem hnot
          rw [ite_eq_left hp, ite_eq_right hx.1, ite_eq_right hx.2, add_zero, hμ0, zero_div]
        · rw [ite_eq_right hp, ite_eq_right hx.1, ite_eq_right hx.2, add_zero]
    have hmarg_ν (v : Fin n) (col : Fin q) :
        singleSiteMarginal ν v col =
          (if σ true v = col then (1 / 2 : ℝ) else 0) +
            (if σ false v = col then 1 / 2 else 0) := by
      rw [singleSiteMarginal_def, Finset.sum_filter]
      have hpt (x : Fin n → Fin q) :
          (if x v = col then ν x else 0) =
            (if x = σ true then (if σ true v = col then (1 / 2 : ℝ) else 0) else 0) +
            (if x = σ false then (if σ false v = col then (1 / 2 : ℝ) else 0) else 0) := by
        rw [hν_eq x]
        by_cases h1 : x = σ true
        · subst h1; simp [hσ_ne]
        · by_cases h2 : x = σ false
          · subst h2; simp [hσ_ne.symm]
          · simp [h1, h2]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hmarg_spine (i : Fin k) (b : Bool) :
        singleSiteMarginal ν (c.spine i) (altColor b i) = 1 / 2 := by
      rw [hmarg_ν, hσ_spine, hσ_spine]
      cases b
      · simp [halt_ne i]
      · simp [(halt_ne i).symm]
    have hcond_ν (i : Fin k) (b : Bool) (x : Fin n → Fin q) :
        condSpinDist ν {c.spine i} (fun _ ↦ altColor b i) x = if x = σ b then 1 else 0 := by
      rw [condSpinDist_def]; dsimp only; rw [pinMass_singleton, hmarg_spine i b]
      by_cases hxb : x = σ b
      · subst hxb
        have hcond : ∀ v : ({c.spine i} : Finset (Fin n)), σ b v.1 = altColor b i := fun v ↦ by
          rw [Finset.mem_singleton.mp v.2, hσ_spine]
        rw [ite_eq_left hcond, ite_eq_left rfl, hν_eq (σ b)]
        cases b
        · simp [hσ_ne.symm]
        · simp [hσ_ne]
      · rw [ite_eq_right hxb]
        by_cases hcond : ∀ v : ({c.spine i} : Finset (Fin n)), x v.1 = altColor b i
        · rw [ite_eq_left hcond, hν_eq x]
          have hnot_other : x ≠ σ (!b) := by
            intro h; subst h
            have hi := hcond ⟨c.spine i, Finset.mem_singleton_self _⟩
            rw [hσ_spine] at hi
            cases b
            · exact halt_ne i hi
            · exact (halt_ne i).symm hi
          cases b
          · rw [Bool.not_false] at hnot_other; simp [hxb, hnot_other]
          · rw [Bool.not_true] at hnot_other; simp [hxb, hnot_other]
        · rw [ite_eq_right hcond]
    have hmarg_cond (i j : Fin k) (b b' : Bool) :
        singleSiteMarginal (condSpinDist ν {c.spine i} (fun _ ↦ altColor b i))
          (c.spine j) (altColor b' j) = if b = b' then 1 else 0 := by
      rw [singleSiteMarginal_def, Finset.sum_filter]; simp_rw [hcond_ν i b]
      have hpt (x : Fin n → Fin q) :
          (if x (c.spine j) = altColor b' j then (if x = σ b then (1 : ℝ) else 0) else 0) =
            if x = σ b then (if b = b' then 1 else 0) else 0 := by
        by_cases hx : x = σ b
        · subst hx; rw [ite_eq_left rfl, hσ_spine]
          cases b <;> cases b'
          · simp
          · simp [(halt_ne j).symm]
          · simp [halt_ne j]
          · simp
        · simp [hx]
      simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    let pairFn : Fin k × Bool → ↥(activePairs μ Λ τ) := fun p ↦
      ⟨(c.spine p.1, altColor p.2 p.1), mem_activePairs.mpr ⟨by
        simp [Λ, c.mem_spineSet], by rw [hmarg_spine p.1 p.2]; norm_num⟩⟩
    have hpair_bij : Function.Bijective pairFn := by
      refine ⟨?_, ?_⟩
      · rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
        have hi : i₁ = i₂ := c.spine_inj (congrArg (fun a : ↥(activePairs μ Λ τ) ↦ a.1.1) h)
        subst hi
        have h2 : altColor b₁ i₁ = altColor b₂ i₁ :=
          congrArg (fun a : ↥(activePairs μ Λ τ) ↦ a.1.2) h
        have hb : b₁ = b₂ := by
          cases b₁ <;> cases b₂
          · rfl
          · exact absurd h2.symm (halt_ne i₁)
          · exact absurd h2 (halt_ne i₁)
          · rfl
        exact Prod.ext rfl hb
      · rintro ⟨⟨v, col⟩, hp⟩
        obtain ⟨hvΛ, hpos⟩ := mem_activePairs.mp hp
        obtain ⟨i, rfl⟩ := c.mem_spineSet.mp (by simpa [Λ] using hvΛ)
        rw [hmarg_ν, hσ_spine, hσ_spine] at hpos
        by_cases hct : altColor true i = col
        · exact ⟨(i, true), Subtype.ext (Prod.ext rfl hct)⟩
        · by_cases hcf : altColor false i = col
          · exact ⟨(i, false), Subtype.ext (Prod.ext rfl hcf)⟩
          · simp [hct, hcf] at hpos
    let ePair : Fin k × Bool ≃ ↥(activePairs μ Λ τ) := Equiv.ofBijective pairFn hpair_bij
    let w : ↥(activePairs μ Λ τ) → ℝ := fun a ↦ if (ePair.symm a).2 then 1 else -1
    have hw_apply (i : Fin k) (b : Bool) : w (ePair (i, b)) = if b then 1 else -1 := by simp [w]
    have hw0 : w ≠ 0 := by
      intro h0
      have := congrArg (fun f ↦ f (ePair (⟨0, hk⟩, true))) h0
      simp [w] at this
    have hinf (i j : Fin k) (b b' : Bool) :
        influenceMatrix μ Λ τ (ePair (i, b)) (ePair (j, b')) =
          if i = j then 0 else if b = b' then (1 / 2 : ℝ) else -(1 / 2) := by
      rw [influenceMatrix_def]
      change (if c.spine i = c.spine j then 0 else
        singleSiteMarginal (condSpinDist ν {c.spine i} (fun _ ↦ altColor b i))
          (c.spine j) (altColor b' j) - singleSiteMarginal ν (c.spine j) (altColor b' j)) = _
      by_cases hij : i = j
      · subst hij; simp
      · have hne : c.spine i ≠ c.spine j := fun h ↦ hij (c.spine_inj h)
        rw [ite_eq_right hne, ite_eq_right hij, hmarg_cond, hmarg_spine]
        split_ifs <;> norm_num
    have heig : influenceMatrix μ Λ τ *ᵥ w = ((k : ℝ) - 1) • w := by
      ext a
      obtain ⟨⟨i, b⟩, rfl⟩ := ePair.surjective a
      rw [Pi.smul_apply, smul_eq_mul, hw_apply, Matrix.mulVec, dotProduct,
        ← Equiv.sum_comp ePair, Fintype.sum_prod_type]
      have hinner (j : Fin k) :
          ∑ b' : Bool, influenceMatrix μ Λ τ (ePair (i, b)) (ePair (j, b')) * w (ePair (j, b')) =
            if i = j then 0 else if b then (1 : ℝ) else -1 := by
        simp_rw [hinf, hw_apply]
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ite_false, Fintype.sum_bool]; cases b <;> norm_num
      simp_rw [hinner]
      have hsum_j : ∑ j : Fin k, (if i = j then (0 : ℝ) else if b then 1 else -1) =
          ((k - 1 : ℕ) : ℝ) * (if b then 1 else -1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
        have herase :
            ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else if b then 1 else -1) =
              ∑ _j ∈ Finset.univ.erase i, (if b then (1 : ℝ) else -1) :=
          Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1.symm
        rw [herase, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [hsum_j, Nat.cast_sub hk, Nat.cast_one]
    exact le_spectralIndep_of_mem_spectrum hτ_pos
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw0, heig⟩)
  · let u₀ : Fin n := c.spine ⟨0, hk⟩
    have hu₀ : u₀ ∉ Λ := by simp [Λ, u₀, c.mem_spineSet]
    let Λ' : Finset (Fin n) := insert u₀ Λ
    let τ₀ : Λ' → Fin q := insertPin Λ τ u₀ c₀
    let τ₁ : Λ' → Fin q := insertPin Λ τ u₀ c₁
    have hτ_iff (b : Bool) (x : Fin n → Fin q) :
        (x ∈ properListColorings G L ∧
          ∀ v : Λ', x v.1 = (if b then τ₀ v else τ₁ v)) ↔ x = σ b := by
      have hpin_iff : (∀ v : Λ', x v.1 = (if b then τ₀ v else τ₁ v)) ↔
          (∀ v : Λ, x v.1 = τ v) ∧ x u₀ = if b then c₀ else c₁ := by
        constructor
        · intro h
          refine ⟨fun v ↦ ?_, ?_⟩
          · have hvne : v.1 ≠ u₀ := fun heq ↦ hu₀ (heq ▸ v.2)
            have hv := h ⟨v.1, Finset.mem_insert_of_mem v.2⟩
            cases b <;> simpa [τ₀, τ₁, insertPin_def, hvne] using hv
          · have hu := h ⟨u₀, Finset.mem_insert_self u₀ Λ⟩
            cases b <;> simpa [τ₀, τ₁, insertPin_def] using hu
        · rintro ⟨hΛ, hu⟩ v
          by_cases hv : v.1 = u₀
          · cases b <;> simp [τ₀, τ₁, insertPin_def, hv, hu]
          · have hvΛ : v.1 ∈ Λ := (Finset.mem_insert.mp v.2).resolve_left hv
            cases b <;> simp [τ₀, τ₁, insertPin_def, hv, hΛ ⟨v.1, hvΛ⟩]
      rw [hpin_iff]
      constructor
      · rintro ⟨hΩ, hΛ, hu⟩
        rcases (hchar x).mp ⟨hΩ, hΛ⟩ with rfl | rfl
        · cases b
          · rw [hσ_spine] at hu
            exact absurd (by simpa [altColor] using hu) hc01
          · rfl
        · cases b
          · rfl
          · rw [hσ_spine] at hu
            exact absurd (by simpa [altColor] using hu) hc01.symm
      · rintro rfl
        have hm := (hchar (σ b)).mpr (by cases b <;> simp)
        refine ⟨hm.1, hm.2, ?_⟩; rw [hσ_spine]; cases b <;> simp [altColor]
    have hpinMass_b (b : Bool) : pinMass μ Λ' (if b then τ₀ else τ₁) = N⁻¹ := by
      rw [pinMass_def, Finset.sum_filter]
      have hpt (x : Fin n → Fin q) :
          (if ∀ v : Λ', x v.1 = (if b then τ₀ else τ₁) v then μ x else 0) =
            if x = σ b then N⁻¹ else 0 := by
        by_cases hx : x = σ b
        · subst hx
          have h := (hτ_iff b (σ b)).mpr rfl
          have hμx : μ (σ b) = N⁻¹ := uniformListColoringDist_of_mem h.1
          have hpin : ∀ v : Λ', σ b v.1 = (if b then τ₀ else τ₁) v := fun v ↦ by
            cases b <;> exact h.2 v
          simp [hpin, hμx]
        · rw [ite_eq_right hx]
          by_cases hp : ∀ v : Λ', x v.1 = (if b then τ₀ else τ₁) v
          · have hnot : x ∉ properListColorings G L := fun hm ↦ hx ((hτ_iff b x).mp ⟨hm, fun v ↦ by
              cases b <;> exact hp v⟩)
            simp [hp, μ, uniformListColoringDist_of_notMem hnot]
          · rw [ite_eq_right hp]
      simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hτ₀_pos : 0 < pinMass μ Λ' τ₀ := by
      have := hpinMass_b true; simp only [ite_true] at this; rw [this]; positivity
    have hτ₁_pos : 0 < pinMass μ Λ' τ₁ := by
      have := hpinMass_b false; simp only [Bool.false_eq_true, ite_false] at this
      rw [this]; positivity
    have hcond_b (b : Bool) (x : Fin n → Fin q) :
        condSpinDist μ Λ' (if b then τ₀ else τ₁) x = if x = σ b then 1 else 0 := by
      rw [condSpinDist_def]; dsimp only; rw [hpinMass_b b]
      by_cases hx : x = σ b
      · subst hx
        have h := (hτ_iff b (σ b)).mpr rfl
        have hμx : μ (σ b) = N⁻¹ := uniformListColoringDist_of_mem h.1
        have hpin : ∀ v : Λ', σ b v.1 = (if b then τ₀ else τ₁) v := fun v ↦ by
          cases b <;> exact h.2 v
        rw [ite_eq_left hpin, ite_eq_left rfl, hμx, div_self (inv_ne_zero hΩ_pos.ne')]
      · rw [ite_eq_right hx]
        by_cases hp : ∀ v : Λ', x v.1 = (if b then τ₀ else τ₁) v
        · have hnot : x ∉ properListColorings G L := fun hm ↦ hx ((hτ_iff b x).mp ⟨hm, fun v ↦ by
            cases b <;> exact hp v⟩)
          simp [hp, μ, uniformListColoringDist_of_notMem hnot]
        · rw [ite_eq_right hp]
    have hmarg_b (b : Bool) (v : Fin n) (col : Fin q) :
        singleSiteMarginal (condSpinDist μ Λ' (if b then τ₀ else τ₁)) v col =
          if σ b v = col then 1 else 0 := by
      rw [singleSiteMarginal_def, Finset.sum_filter]; simp_rw [hcond_b b]
      have hpt (x : Fin n → Fin q) :
          (if x v = col then (if x = σ b then (1 : ℝ) else 0) else 0) =
            if x = σ b then (if σ b v = col then 1 else 0) else 0 := by
        by_cases hx : x = σ b
        · subst hx; simp
        · simp [hx]
      simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hdiff : (Finset.univ.filter (fun v : Λ' ↦ τ₀ v ≠ τ₁ v)).card = 1 := by
      have hfilt : Finset.univ.filter (fun v : Λ' ↦ τ₀ v ≠ τ₁ v) =
          {⟨u₀, Finset.mem_insert_self u₀ Λ⟩} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Subtype.ext_iff]
        by_cases hv : v.1 = u₀
        · simp [τ₀, τ₁, insertPin_def, hv, hc01]
        · simp [τ₀, τ₁, insertPin_def, hv]
      rw [hfilt, Finset.card_singleton]
    have hW1 : (k : ℝ) ≤ wassersteinOne (condSpinDist μ Λ' τ₀) (condSpinDist μ Λ' τ₁) := by
      have htv := sum_tvDistVec_singleSiteMarginal_le_wassersteinOne
        (isProbDist_condSpinDist hμ hτ₀_pos) (isProbDist_condSpinDist hμ hτ₁_pos)
      refine le_trans ?_ htv
      calc (k : ℝ) = (c.spineSet.card : ℝ) := by rw [c.card_spineSet]
        _ = ∑ _v ∈ c.spineSet, (1 : ℝ) := by simp
        _ = ∑ v ∈ c.spineSet,
              tvDistVec (singleSiteMarginal (condSpinDist μ Λ' τ₀) v)
                (singleSiteMarginal (condSpinDist μ Λ' τ₁) v) := by
              refine Finset.sum_congr rfl fun v hv ↦ ?_
              obtain ⟨i, rfl⟩ := c.mem_spineSet.mp hv
              have hm0 : singleSiteMarginal (condSpinDist μ Λ' τ₀) (c.spine i) =
                  fun col ↦ if altColor true i = col then 1 else 0 := by
                ext col; simpa [hσ_spine] using hmarg_b true (c.spine i) col
              have hm1 : singleSiteMarginal (condSpinDist μ Λ' τ₁) (c.spine i) =
                  fun col ↦ if altColor false i = col then 1 else 0 := by
                ext col; simpa [hσ_spine] using hmarg_b false (c.spine i) col
              rw [hm0, hm1, tvDistVec_dirac_ne (halt_ne i)]
        _ ≤ ∑ v : Fin n,
              tvDistVec (singleSiteMarginal (condSpinDist μ Λ' τ₀) v)
                (singleSiteMarginal (condSpinDist μ Λ' τ₁) v) :=
              Finset.sum_le_univ_sum_of_nonneg fun v ↦ by
                rw [tvDistVec_apply]
                exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact hW1.trans (le_couplingIndep_of_wassersteinOne hμ hτ₀_pos hτ₁_pos hdiff)

/-- Deterministic spectral-independence lower bound on any `q`-colorable graph containing an
isolated decorated path `H_k`: `SI(μ_{G,q}) ≥ k - 1`. -/
theorem sub_one_le_spectralIndep_of_isIsolatedDecoratedPath {n k q : ℕ}
    (hk : 1 ≤ k) (hq : 2 ≤ q) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hcol : G.Colorable q) {c : DecoratedPathCand n k q}
    (hc : IsIsolatedDecoratedPath G c) :
    (k : ℝ) - 1 ≤
      spectralIndep (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))) :=
  (spectralIndep_and_couplingIndep_of_isIsolatedDecoratedPath hk hq hcol hc).1

/-- Deterministic coupling-independence lower bound on any `q`-colorable graph containing an
isolated decorated path `H_k`: `CI(μ_{G,q}) ≥ k`. -/
theorem le_couplingIndep_of_isIsolatedDecoratedPath {n k q : ℕ}
    (hk : 1 ≤ k) (hq : 2 ≤ q) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hcol : G.Colorable q) {c : DecoratedPathCand n k q}
    (hc : IsIsolatedDecoratedPath G c) :
    (k : ℝ) ≤
      couplingIndep (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))) :=
  (spectralIndep_and_couplingIndep_of_isIsolatedDecoratedPath hk hq hcol hc).2

end DeterministicLowerBound

/-! ### 3. High-Probability Logarithmic Lower Bounds (`prop:independence-lower-bounds`) -/

section HighProbLowerBounds

private lemma probReal_le_one_of_prob {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (s : Set α) : P.real s ≤ 1 := by
  calc P.real s ≤ P.real Set.univ := measureReal_mono (Set.subset_univ s)
    _ = 1 := by rw [Measure.real, measure_univ, ENNReal.toReal_one]

private lemma tendsto_probReal_inter_one {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    {P : ∀ n, Measure (α n)} [∀ n, IsProbabilityMeasure (P n)]
    {A B : ∀ n, Set (α n)} (hAm : ∀ n, MeasurableSet (A n)) (hBm : ∀ n, MeasurableSet (B n))
    (hA : Tendsto (fun n ↦ (P n).real (A n)) atTop (𝓝 1))
    (hB : Tendsto (fun n ↦ (P n).real (B n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P n).real (A n ∩ B n)) atTop (𝓝 1) := by
  have hlb : Tendsto (fun n ↦ (P n).real (A n) + (P n).real (B n) - 1) atTop (𝓝 1) := by
    simpa using (hA.add hB).sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ probReal_le_one_of_prob (P n) _)
  refine Eventually.of_forall fun n ↦ ?_
  have hcompl : (P n).real (A n ∩ B n)ᶜ ≤ (P n).real (A n)ᶜ + (P n).real (B n)ᶜ := by
    rw [Set.compl_inter]
    exact measureReal_union_le (A n)ᶜ (B n)ᶜ
  rw [probReal_compl_eq_one_sub ((hAm n).inter (hBm n)),
    probReal_compl_eq_one_sub (hAm n), probReal_compl_eq_one_sub (hBm n)] at hcompl
  linarith

/-- **Logarithmic lower bounds on coupling and spectral independence** (`arXiv:2610.25391v2`,
Proposition `prop:independence-lower-bounds`): for every `η ∈ (0, 1)`, sufficiently large `d > 1`,
and every integer `q ≥ (1 + η) d`, there exists `c > 0` such that with probability tending to `1`
under `G(n, d/n)`, `G` is `q`-colorable and both `CI(μ_{G,q}) ≥ c ln n` and
`SI(μ_{G,q}) ≥ c ln n`. -/
theorem independence_lower_bounds {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ d₀ : ℝ, 1 < d₀ ∧ ∀ d ≥ d₀, ∀ q : ℕ, (1 + η) * d ≤ (q : ℝ) →
      ∃ c : ℝ, 0 < c ∧
        Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
          {G : SimpleGraph (Fin n) | G.Colorable q ∧
            ∀ [DecidableRel G.Adj],
              let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
              c * Real.log n ≤ couplingIndep μ ∧ c * Real.log n ≤ spectralIndep μ})
          atTop (𝓝 1) := by
  obtain ⟨_, C_r, _, hCr, hlog_r⟩ := localScales_log_bounds hη₀ hη₁
  obtain ⟨d₁, _, hocc⟩ := high_degree_small_occupancy_tendsto_of_le hη₀ hCr.le
  refine ⟨max d₁ (localThresholdD η),
    lt_of_lt_of_le (localThresholdD_gt_one hη₀ hη₁) (le_max_right _ _), ?_⟩
  intro d hd q hq
  have hd_thr : localThresholdD η ≤ d := le_trans (le_max_right _ _) hd
  have hd₁ : d₁ ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : 1 < d := lt_of_lt_of_le (localThresholdD_gt_one hη₀ hη₁) hd_thr
  obtain ⟨_, hD_ub, hD2, _, _⟩ := erCutoffD_bounds_of_threshold hη₀ hη₁ hd_thr
  have hDq : erCutoffD η d < q := by
    have hlt : (erCutoffD η d : ℝ) < (q : ℝ) := by nlinarith
    exact_mod_cast hlt
  have hq3 : 3 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  let L : ℝ := decoratedPathL d q
  have hLpos : 0 < L := decoratedPathL_pos hd1 hq3
  let c : ℝ := (4 * L)⁻¹
  refine ⟨c, by positivity, ?_⟩
  let r : ℕ := localScaler η d
  have hr_le : (r : ℝ) ≤ C_r * (Real.log d) ^ 2 := (hlog_r d hd_thr).2
  have hloc : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
      (EventLocalTreeOrUnicyclic n (5 * erL d n))) atTop (𝓝 1) :=
    locally_tree_or_unicyclic_tendsto hd1
  have hmaj_cond : Tendsto (fun n : ℕ ↦
      ((G(Fin n, erEdgeProb d n))[|EventLocalTreeOrUnicyclic n (5 * erL d n)]).real
        (EventMajorGood n (erCutoffD η d) (erL d n / 4) r)) atTop (𝓝 1) :=
    hocc d hd₁ r hr_le
  have hloc_maj : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
      (EventLocalTreeOrUnicyclic n (5 * erL d n) ∩
        EventMajorGood n (erCutoffD η d) (erL d n / 4) r)) atTop (𝓝 1) := by
    have hprod : Tendsto (fun n : ℕ ↦
        ((G(Fin n, erEdgeProb d n))[|EventLocalTreeOrUnicyclic n (5 * erL d n)]).real
          (EventMajorGood n (erCutoffD η d) (erL d n / 4) r) *
        (G(Fin n, erEdgeProb d n)).real
          (EventLocalTreeOrUnicyclic n (5 * erL d n))) atTop (𝓝 1) := by
      simpa using hmaj_cond.mul hloc
    refine hprod.congr' ?_
    filter_upwards [hloc.eventually (lt_mem_nhds zero_lt_one)] with n hpos
    let μn := G(Fin n, erEdgeProb d n)
    let B := EventLocalTreeOrUnicyclic n (5 * erL d n)
    let A := EventMajorGood n (erCutoffD η d) (erL d n / 4) r
    have hmB : MeasurableSet B := (Set.toFinite B).measurableSet
    have hcond : (μn[|B]).real A = μn.real (B ∩ A) / μn.real B := by
      rw [measureReal_def, ProbabilityTheory.cond_apply hmB, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, div_eq_inv_mul]
    rw [hcond, div_mul_cancel₀ _ hpos.ne']
  have hpath : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
      {G : SimpleGraph (Fin n) |
        ∃ cand : DecoratedPathCand n (decoratedPathK d q n) q, IsIsolatedDecoratedPath G cand})
      atTop (𝓝 1) :=
    decorated_path_exists_whp hd1 hq3
  have hinter : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
      ((EventLocalTreeOrUnicyclic n (5 * erL d n) ∩
          EventMajorGood n (erCutoffD η d) (erL d n / 4) r) ∩
        {G : SimpleGraph (Fin n) |
          ∃ cand : DecoratedPathCand n (decoratedPathK d q n) q,
            IsIsolatedDecoratedPath G cand})) atTop (𝓝 1) :=
    tendsto_probReal_inter_one (fun n ↦ (Set.toFinite _).measurableSet)
      (fun n ↦ (Set.toFinite _).measurableSet) hloc_maj hpath
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2ed : 0 < Real.log (2 * Real.exp 1 * d) :=
    Real.log_pos (by nlinarith [Real.one_le_exp zero_le_one])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ probReal_le_one_of_prob (G(Fin n, erEdgeProb d n)) _)
  filter_upwards [hlog_top.eventually_ge_atTop (4 * (1000 * Real.log (2 * Real.exp 1 * d))),
    hlog_top.eventually_ge_atTop (8 * L)] with n hlog_L hlog_K
  have h4L : 4 ≤ erL d n := by
    rw [erL_def]
    exact Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; exact hlog_L)
  have h1K : 1 ≤ decoratedPathK d q n := by
    rw [decoratedPathK_def]
    exact Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; push_cast; linarith)
  have hc_le : c * Real.log n ≤ (decoratedPathK d q n : ℝ) - 1 := by
    have hK_gt : Real.log n / (2 * L) - 1 < (decoratedPathK d q n : ℝ) := by
      rw [decoratedPathK_def]; exact Nat.sub_one_lt_floor _
    have hdiff : c * Real.log n ≤ Real.log n / (2 * L) - 2 := by
      dsimp only [c]
      have h4Lpos : 0 < 4 * L := by positivity
      have hsub : Real.log n / (2 * L) - 2 - (4 * L)⁻¹ * Real.log n =
          (Real.log n - 8 * L) / (4 * L) := by
        field_simp [hLpos.ne']; ring
      have hnn : 0 ≤ (Real.log n - 8 * L) / (4 * L) := div_nonneg (by linarith) h4Lpos.le
      linarith
    linarith
  refine measureReal_mono ?_
  rintro G ⟨⟨hG_loc, hG_maj⟩, ⟨cand, hcand⟩⟩
  have hcol : G.Colorable q :=
    colorable_of_localTreeOrUnicyclic_inter_majorGood h4L hDq hq3 hG_loc hG_maj
  refine ⟨hcol, fun [_] ↦ ?_⟩
  have hsi := sub_one_le_spectralIndep_of_isIsolatedDecoratedPath h1K hq2 hcol hcand
  have hci := le_couplingIndep_of_isIsolatedDecoratedPath h1K hq2 hcol hcand
  exact ⟨hc_le.trans (by linarith), hc_le.trans hsi⟩

end HighProbLowerBounds

end Papers.arxiv_2610_25391

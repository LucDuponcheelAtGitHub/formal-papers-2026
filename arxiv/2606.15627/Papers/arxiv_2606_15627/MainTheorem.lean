module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Su Gao, Tianhao Wang, "Strong Marker Sets for Arbitrary Generating Sets", arXiv:2606.15627,
https://arxiv.org/abs/2606.15627. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2606_15627.InductionPartB
public import Papers.arxiv_2606_15627.MarkerConstruction
public import Papers.arxiv_2606_15627.EdgeColoringCore

/-!
# Main Strong Marker Theorem and Continuous Edge Coloring Corollary

This module assembles the headline results of Su Gao and Tianhao Wang, *Strong Marker Sets for
Arbitrary Generating Sets* (`arXiv:2606.15627`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Main theorem (`thm:main`, `SMLAG.tex:154-161`)**: `exists_strong_marker_set`, producing for
  every $n, d_0 \ge 1$ and every finite generating set $S \subseteq \mathbb{Z}^n$ with $0 \notin S$
  a positive integer $\Delta \ge 1$ and a clopen strong marker set
  $M \subseteq F(2^{\mathbb{Z}^n})$ with Euclidean spacing at least $d_0$ and uniform bidirectional
  reachability $\le \Delta$ along every $v \in S$.
- **Supremum-norm remark (`rem:infinity`, `SMLAG.tex:163-174`)**:
  `exists_strong_marker_set_supNorm`, deducing the same strong marker theorem for the standard
  $\ell^\infty$ orbit metric `Descriptive.orbitDist`.
- **Continuous edge coloring (`cor:coloring`, `SMLAG.tex:188-192, 1406-1461`)**:
  `exists_continuous_proper_edgeColoring_schreierGraph`, constructing a continuous proper edge
  $(2|S| + 1)$-coloring of `Descriptive.schreierGraph (A := Bool) S` for every finite generating set
  $S \subseteq \mathbb{Z}^n$ ($n \ge 1$).
- **Non-vacuity witnesses**: `exists_two_dim_nonaxis_strong_marker_and_coloring_witness`,
  unconditionally instantiating all three headline theorems on $\mathbb{Z}^2$ with the non-axis
  generating set $\{(1, 0), (1, 1)\}$ and $d_0 = 2$.

## Main declarations

- `Papers.arxiv_2606_15627.exists_strong_marker_set`
- `Papers.arxiv_2606_15627.exists_strong_marker_set_supNorm`
- `Papers.arxiv_2606_15627.exists_continuous_proper_edgeColoring_schreierGraph`
- `Papers.arxiv_2606_15627.exists_two_dim_nonaxis_strong_marker_and_coloring_witness`

## Source correspondence

- `SMLAG.tex`:
  - Theorem 1.2 (lines 154–161, proof Section 4 lines 907–1405): `exists_strong_marker_set`
    (with counterexample `not_thm_main_of_zero_mem` in `MarkerConstruction.lean`).
  - Remark after Theorem 1.2 (lines 163–174): `exists_strong_marker_set_supNorm`
    (with counterexample `not_rem_infinity_of_zero_mem` in `MarkerConstruction.lean`).
  - Corollary 1.3 (lines 188–192, proof Section 5 lines 1406–1461):
    `exists_continuous_proper_edgeColoring_schreierGraph`.
-/

public section

namespace Papers.arxiv_2606_15627

open Set Topology Descriptive
open scoped ENNReal

section MainResults

/-- **Main theorem (`thm:main`, `SMLAG.tex:154-161`)**: for any integers `n, d₀ ≥ 1` and any finite
generating set `S ⊆ ℤ^n` with `0 ∉ S`, there exist `Δ ≥ 1` and a clopen strong marker set
`M ⊆ F(2^{ℤ^n})` such that:
1. distinct points `x, y ∈ M` in the same orbit satisfy `d₀ ≤ orbitEuclidDist x y`;
2. for every `v ∈ S` and every `x ∈ F(2^{ℤ^n})`, there exist `a, b ≤ Δ` such that
   `freeShift (a • v) x ∈ M` and `freeShift (-(b • v)) x ∈ M`. -/
theorem exists_strong_marker_set {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    {S : Set (Fin n → ℤ)} (hS : S.Finite) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hgen : AddSubgroup.closure S = ⊤) :
    ∃ (Δ : ℕ) (M : Set (addFreePart Bool (Fin n → ℤ))),
      1 ≤ Δ ∧ IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℝ≥0∞) ≤ orbitEuclidDist x y) ∧
      (∀ v ∈ S, ∀ x : addFreePart Bool (Fin n → ℤ),
        (∃ a : ℕ, a ≤ Δ ∧ freeShift ((a : ℤ) • v) x ∈ M) ∧
        (∃ b : ℕ, b ≤ Δ ∧ freeShift (-((b : ℤ) • v)) x ∈ M)) := by
  obtain ⟨P⟩ := exists_constructionParams hn hd₀ hS h0 hgen
  obtain ⟨F⟩ := exists_clopenFramework hn P.one_le_D P.one_le_delta
  obtain ⟨st⟩ := exists_final_roundState P F
  exact exists_strong_marker_set_of_roundState P F st

/-- **Supremum-norm strong marker theorem (`rem:infinity`, `SMLAG.tex:163-174`)**: for any integers
`n, d₀ ≥ 1` and any finite generating set `S ⊆ ℤ^n` with `0 ∉ S`, there exist `Δ ≥ 1` and a clopen
strong marker set `M ⊆ F(2^{ℤ^n})` with `ρ_∞`-spacing (`Descriptive.orbitDist`) at least `d₀` and
uniform bidirectional reachability at most `Δ` along every `v ∈ S`. -/
theorem exists_strong_marker_set_supNorm {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    {S : Set (Fin n → ℤ)} (hS : S.Finite) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hgen : AddSubgroup.closure S = ⊤) :
    ∃ (Δ : ℕ) (M : Set (addFreePart Bool (Fin n → ℤ))),
      1 ≤ Δ ∧ IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℕ∞) ≤ Descriptive.orbitDist x y) ∧
      (∀ v ∈ S, ∀ x : addFreePart Bool (Fin n → ℤ),
        (∃ a : ℕ, a ≤ Δ ∧ freeShift ((a : ℤ) • v) x ∈ M) ∧
        (∃ b : ℕ, b ≤ Δ ∧ freeShift (-((b : ℤ) • v)) x ∈ M)) :=
  exists_strong_marker_set_supNorm_of_euclid hn hd₀ fun _ hd ↦
    exists_strong_marker_set hn hd hS h0 hgen

/-- **Continuous edge coloring corollary (`cor:coloring`, `SMLAG.tex:188-192, 1406-1461`)**:
for every `n ≥ 1` and every finite generating set `S ⊆ ℤ^n`, there is a continuous proper edge
`(2 * S.card + 1)`-coloring of the Schreier graph `Descriptive.schreierGraph (A := Bool) S` on
`F(2^{ℤ^n})`. -/
theorem exists_continuous_proper_edgeColoring_schreierGraph {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin n → ℤ)) (hgen : AddSubgroup.closure (S : Set (Fin n → ℤ)) = ⊤) :
    ∃ c : (Descriptive.schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).EdgeLabeling
        (Fin (2 * S.card + 1)),
      (Descriptive.schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).IsProperEdgeColoring c ∧
      Continuous (fun p : {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) //
          (Descriptive.schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).Adj p.1 p.2} ↦
        c ⟨s(p.1.1, p.1.2), p.2⟩) := by
  classical
  have hgen_erase :
      AddSubgroup.closure ((S.erase 0 : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)) = ⊤ := by
    rw [Finset.coe_erase]
    have hsub : (S : Set (Fin n → ℤ)) ⊆
        (AddSubgroup.closure ((S : Set (Fin n → ℤ)) \ {0}) : Set (Fin n → ℤ)) := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact AddSubgroup.zero_mem _
      · exact AddSubgroup.subset_closure ⟨hx, hx0⟩
    exact top_le_iff.mp (hgen ▸ (AddSubgroup.closure_le _).mpr hsub)
  refine exists_continuous_proper_edgeColoring_of_strongMarker hn S hgen fun d₀ hd₀ ↦ ?_
  have h0_erase : (0 : Fin n → ℤ) ∉ ((S.erase 0 : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)) := by
    simp
  exact exists_strong_marker_set hn hd₀ (S.erase 0).finite_toSet h0_erase hgen_erase

end MainResults

section Witnesses

private lemma closure_nonaxis_two_dim :
    let S : Finset (Fin 2 → ℤ) := {![1, 0], ![1, 1]}
    AddSubgroup.closure (S : Set (Fin 2 → ℤ)) = ⊤ := by
  intro S
  rw [eq_top_iff]
  intro x _
  have he0 : (![1, 0] : Fin 2 → ℤ) ∈ AddSubgroup.closure (S : Set (Fin 2 → ℤ)) :=
    AddSubgroup.subset_closure (by simp [S])
  have he01 : (![1, 1] : Fin 2 → ℤ) ∈ AddSubgroup.closure (S : Set (Fin 2 → ℤ)) :=
    AddSubgroup.subset_closure (by simp [S])
  have he1 : (![0, 1] : Fin 2 → ℤ) ∈ AddSubgroup.closure (S : Set (Fin 2 → ℤ)) := by
    have hsub : (![1, 1] : Fin 2 → ℤ) - ![1, 0] = ![0, 1] := by
      ext i; fin_cases i <;> decide
    rw [← hsub]
    exact AddSubgroup.sub_mem _ he01 he0
  have hx : x = x 0 • (![1, 0] : Fin 2 → ℤ) + x 1 • (![0, 1] : Fin 2 → ℤ) := by
    ext i; fin_cases i <;> simp
  rw [hx]
  exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ he0 _) (AddSubgroup.zsmul_mem _ he1 _)

/-- Unconditional non-vacuity witness on $\mathbb{Z}^2$ for the non-axis generating set
$S = \{(1, 0), (1, 1)\}$ and $d_0 = 2$: instantiates `exists_strong_marker_set`,
`exists_strong_marker_set_supNorm`, and `exists_continuous_proper_edgeColoring_schreierGraph`
(a continuous proper $5$-edge-coloring of the Schreier graph). -/
theorem exists_two_dim_nonaxis_strong_marker_and_coloring_witness :
    let S : Finset (Fin 2 → ℤ) := {![1, 0], ![1, 1]}
    (∃ (Δ : ℕ) (M : Set (addFreePart Bool (Fin 2 → ℤ))),
      1 ≤ Δ ∧ IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (2 : ℝ≥0∞) ≤ orbitEuclidDist x y) ∧
      (∀ v ∈ (S : Set (Fin 2 → ℤ)), ∀ x : addFreePart Bool (Fin 2 → ℤ),
        (∃ a : ℕ, a ≤ Δ ∧ freeShift ((a : ℤ) • v) x ∈ M) ∧
        (∃ b : ℕ, b ≤ Δ ∧ freeShift (-((b : ℤ) • v)) x ∈ M))) ∧
    (∃ (Δ : ℕ) (M : Set (addFreePart Bool (Fin 2 → ℤ))),
      1 ≤ Δ ∧ IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (2 : ℕ∞) ≤ Descriptive.orbitDist x y) ∧
      (∀ v ∈ (S : Set (Fin 2 → ℤ)), ∀ x : addFreePart Bool (Fin 2 → ℤ),
        (∃ a : ℕ, a ≤ Δ ∧ freeShift ((a : ℤ) • v) x ∈ M) ∧
        (∃ b : ℕ, b ≤ Δ ∧ freeShift (-((b : ℤ) • v)) x ∈ M))) ∧
    (∃ c : (Descriptive.schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))).EdgeLabeling (Fin 5),
      (Descriptive.schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))).IsProperEdgeColoring c ∧
      Continuous (fun p : {p : addFreePart Bool (Fin 2 → ℤ) × addFreePart Bool (Fin 2 → ℤ) //
          (Descriptive.schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))).Adj p.1 p.2} ↦
        c ⟨s(p.1.1, p.1.2), p.2⟩)) := by
  intro S
  have hgen : AddSubgroup.closure (S : Set (Fin 2 → ℤ)) = ⊤ := closure_nonaxis_two_dim
  have h0 : (0 : Fin 2 → ℤ) ∉ (S : Set (Fin 2 → ℤ)) := by
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    constructor
    · intro h; exact absurd (congrFun h 0) (by decide)
    · intro h; exact absurd (congrFun h 0) (by decide)
  have hcard : 2 * S.card + 1 = 5 := by
    have hne : (![1, 0] : Fin 2 → ℤ) ≠ ![1, 1] := by
      intro h; exact absurd (congrFun h 1) (by decide)
    simp [S, Finset.card_pair hne]
  refine ⟨exists_strong_marker_set (n := 2) (d₀ := 2) (by decide) (by decide)
      S.finite_toSet h0 hgen,
    exists_strong_marker_set_supNorm (n := 2) (d₀ := 2) (by decide) (by decide)
      S.finite_toSet h0 hgen, ?_⟩
  obtain ⟨c, hc_prop, hc_cont⟩ :=
    exists_continuous_proper_edgeColoring_schreierGraph (by omega : 1 ≤ 2) S hgen
  exact ⟨c.compRight (finCongr hcard),
    hc_prop.compRight_of_injective (finCongr hcard).injective,
    (continuous_of_discreteTopology : Continuous (finCongr hcard)).comp hc_cont⟩

end Witnesses

end Papers.arxiv_2606_15627

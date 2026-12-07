module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain-Sol Sznitman, Klaus Widmayer, "On
   Large Drift Enhancement for the Relaxation Time of Averages", arXiv:2610.12425,
   https://arxiv.org/abs/2610.12425v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12425.MainTheorem
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Energy-Enstrophy Manifold Example and Support-Graph Connectivity

Formalizes Example 3 of Section 2 of Alain-Sol Sznitman and Klaus Widmayer,
*On Large Drift Enhancement for the Relaxation Time of Averages* (`arXiv:2610.12425`, 2026):

- The paired eigenvalue spectrum `1 = λ_0 = λ_1 < λ_2 = λ_3 < ... < λ_{N-2} = λ_{N-1}` for
  even `N = 2 n` (`n ≥ 4`), Euclidean energy `|x|² = ∑ x_ℓ²`, and enstrophy
  `|x|_{-1}² = ∑ x_ℓ² / λ_ℓ` (`(2.17)`).
- The constant energy-enstrophy manifold `𝕏_{u,v} = {x ∈ ℝ^N : |x|² = u, |x|_{-1}² = v}`
  (`(2.18)`), including:
  1. A counterexample showing that `𝕏_{u,v}` is empty whenever `v < u / λ_{N-1}` (even when
     `0 < v < u` and `u / v ≠ λ_ℓ` for all `ℓ`), documenting the missing lower bound
     `u / λ_N < v` in `(2.18)`.
  2. Construction of an explicit positive point `x⁰ ∈ 𝕏_{u,v}` (`∀ ℓ, 0 < x⁰_ℓ`) whenever
     `u / λ_{N-1} < v < u`.
- The divergence-free quadratic Euler-type vector fields `T_J` (`(2.19)`) and rotational fields
  `R_i` (`(2.20)`), together with their energy, enstrophy, and divergence-free identities
  (`(2.21)`).
- The support graph on active triples `𝒥^s = {J ∈ 𝒥 : s_J ≠ 0}` and the necessary connectivity
  condition `(2.26)`–`(2.28)` for `lim_{a → ∞} \overline{τ}_{rel}(a) = 0`, proved via the
  conserved component energy `F(x) = ∑_{a ∈ S} x_a²` and the `3 × 3` gradient determinant test.

## Main declarations

- `Papers.arxiv_2610_12425.EnergyEnstrophySpectrum`: paired positive eigenvalue spectrum on
  `Fin (2 * n)` (`n ≥ 4`).
- `Papers.arxiv_2610_12425.energySq`, `enstrophySq`, `energyEnstrophyManifold`: `(2.17)`–`(2.18)`.
- `Papers.arxiv_2610_12425.energyEnstrophyManifold_empty_of_lt_div`: counterexample showing
  `𝕏_{u,v} = ∅` when `v < u / λ_{N-1}`.
- `Papers.arxiv_2610_12425.exists_pos_mem_energyEnstrophyManifold`: explicit all-positive point
  `x⁰ ∈ 𝕏_{u,v}` under `u / λ_{N-1} < v < u`.
- `Papers.arxiv_2610_12425.eulerFieldT`, `rotationFieldR`: vector fields `(2.19)`–`(2.20)`.
- `Papers.arxiv_2610_12425.eulerFieldT_identities`, `rotationFieldR_identities`: `(2.21)`.
- `Papers.arxiv_2610_12425.supportGraph`, `componentSupport`, `componentEnergy`:
  `(2.26)`–`(2.27)`.
- `Papers.arxiv_2610_12425.gradientDet_nonzero`,
  `Papers.arxiv_2610_12425.exists_nontrivial_conserved_component`,
  `Papers.arxiv_2610_12425.componentEnergy_nonconst_on_manifold`: `(2.26)`.

## Source correspondence

- Equations `(2.17)`–`(2.18)`: `energySq`, `enstrophySq`, `enstrophySq_le_energySq`,
  `energyEnstrophyManifold`, `exists_pos_mem_energyEnstrophyManifold`.
- Equations `(2.19)`–`(2.21)`: `eulerFieldT`, `rotationFieldR`, `eulerFieldT_identities`,
  `rotationFieldR_identities`.
- Equations `(2.24)`–`(2.28)`: `driftFieldB`, `supportGraph`, `componentEnergy_drift_zero`,
  `gradientDet_nonzero`, `exists_nontrivial_conserved_component`,
  `componentEnergy_nonconst_on_manifold`.

## Formalization Notes

- Equation `(2.18)` (`Enhancement_arXiv.tex:557-560`): states that `𝕏_{u,v}` is a smooth compact
  connected submanifold of `ℝ^N` for `0 < v < u` with `u / v ≠ λ_ℓ`, omitting `u / λ_N < v`.
  Formalized in `energyEnstrophyManifold_empty_of_lt_div` (and witnessed on `N = 8, u = 10, v = 1`
  in `errata_2_18_empty_counterexample`).
-/

public section

noncomputable section

open Filter Topology Matrix
open scoped BigOperators

namespace Papers.arxiv_2610_12425

/-! ### Paired Spectrum, Energy, Enstrophy, and Manifold `𝕏_{u,v}` `(2.17)`–`(2.18)` -/

/-- Paired positive eigenvalue spectrum `1 = λ_0 = λ_1 < λ_2 = λ_3 < ... < λ_{2n-2} = λ_{2n-1}`
on `Fin (2 * n)` with `n ≥ 4` (0-indexed version of `1 = λ_1 = λ_2 < ... < λ_{N-1} = λ_N`). -/
structure EnergyEnstrophySpectrum where
  /-- Half-dimension `n ≥ 4`, giving ambient dimension `N = 2 * n ≥ 8`. -/
  n : ℕ
  /-- Dimension bound `n ≥ 4`. -/
  hn : 4 ≤ n
  /-- Eigenvalue sequence `λ : Fin (2 * n) → ℝ`. -/
  lam : Fin (2 * n) → ℝ
  /-- Base pair `λ_0 = 1`. -/
  lam_zero : lam ⟨0, by omega⟩ = 1
  /-- Equal eigenvalues within each pair `(2i, 2i + 1)`. -/
  lam_pair : ∀ i : Fin n, lam ⟨2 * i.1, by omega⟩ = lam ⟨2 * i.1 + 1, by omega⟩
  /-- Strictly increasing eigenvalues across consecutive pairs. -/
  lam_pair_strictMono : ∀ i j : Fin n, i < j →
    lam ⟨2 * i.1, by omega⟩ < lam ⟨2 * j.1, by omega⟩

namespace EnergyEnstrophySpectrum

variable (E : EnergyEnstrophySpectrum)

/-- Ambient Euclidean dimension `N = 2 * n`. -/
abbrev dim : ℕ := 2 * E.n

lemma dim_ge_eight : 8 ≤ E.dim := by
  have := E.hn
  dsimp [dim]
  omega

lemma pairOf_lt (ℓ : Fin E.dim) : ℓ.1 / 2 < E.n := by
  have := ℓ.2
  dsimp [dim] at *
  omega

/-- Pair index `⌊ℓ / 2⌋ : Fin n` of coordinate `ℓ : Fin (2 * n)`. -/
def pairOf (ℓ : Fin E.dim) : Fin E.n :=
  ⟨ℓ.1 / 2, E.pairOf_lt ℓ⟩

lemma two_mul_pairOf_lt (ℓ : Fin E.dim) : 2 * (E.pairOf ℓ).1 < E.dim := by
  have := ℓ.2
  dsimp [pairOf, dim] at *
  omega

lemma two_mul_pairOf_add_one_lt (ℓ : Fin E.dim) (h1 : ℓ.1 % 2 = 1) :
    2 * (E.pairOf ℓ).1 + 1 < E.dim := by
  have := ℓ.2
  dsimp [pairOf, dim] at *
  omega

lemma lam_eq_lam_pairOf (ℓ : Fin E.dim) :
    E.lam ℓ = E.lam ⟨2 * (E.pairOf ℓ).1, E.two_mul_pairOf_lt ℓ⟩ := by
  have hmod : ℓ.1 % 2 = 0 ∨ ℓ.1 % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · congr 1
    ext
    dsimp [pairOf]
    omega
  · have heq : ℓ = ⟨2 * (E.pairOf ℓ).1 + 1, E.two_mul_pairOf_add_one_lt ℓ h1⟩ := by
      ext
      dsimp [pairOf]
      omega
    nth_rw 1 [heq]
    rw [← E.lam_pair (E.pairOf ℓ)]

lemma lam_monotone : Monotone E.lam := by
  intro a b hab
  rw [E.lam_eq_lam_pairOf a, E.lam_eq_lam_pairOf b]
  have hp : E.pairOf a ≤ E.pairOf b := Nat.div_le_div_right hab
  rcases eq_or_lt_of_le hp with heq | hlt
  · apply le_of_eq
    congr 1
    ext
    exact congr_arg (2 * ·) (congr_arg Fin.val heq)
  · exact (E.lam_pair_strictMono _ _ hlt).le

lemma one_le_lam (ℓ : Fin E.dim) : 1 ≤ E.lam ℓ := by
  rw [← E.lam_zero]
  exact E.lam_monotone (Nat.zero_le ℓ.1)

lemma lam_pos (ℓ : Fin E.dim) : 0 < E.lam ℓ :=
  zero_lt_one.trans_le (E.one_le_lam ℓ)

lemma dim_sub_one_lt_dim : E.dim - 1 < E.dim := by
  have := E.hn; dsimp [dim]; omega

/-- Top eigenvalue `λ_{N - 1}` of the spectrum. -/
def topLam : ℝ :=
  E.lam ⟨E.dim - 1, E.dim_sub_one_lt_dim⟩

lemma lam_le_topLam (ℓ : Fin E.dim) : E.lam ℓ ≤ E.topLam :=
  E.lam_monotone (by change ℓ.1 ≤ E.dim - 1; have := ℓ.2; dsimp [dim] at *; omega)

lemma one_lt_topLam : 1 < E.topLam := by
  have hn := E.hn
  have hlt := E.lam_pair_strictMono ⟨0, by omega⟩ ⟨E.n - 1, by omega⟩ (by simp; omega)
  have h0 : (⟨2 * 0, by dsimp [dim]; omega⟩ : Fin E.dim) = ⟨0, by dsimp [dim]; omega⟩ := by
    ext; simp
  rw [h0, E.lam_zero] at hlt
  have htop : E.topLam = E.lam ⟨2 * (E.n - 1), by omega⟩ := by
    rw [topLam, E.lam_eq_lam_pairOf]
    congr 1
    ext
    dsimp [pairOf, dim]
    omega
  rw [htop]
  exact hlt

/-- Squared Euclidean energy `|x|² = ∑_ℓ x_ℓ²` (`(2.17)`). -/
def energySq (x : Fin E.dim → ℝ) : ℝ :=
  ∑ ℓ : Fin E.dim, (x ℓ) ^ 2

/-- Squared enstrophy `|x|_{-1}² = ∑_ℓ x_ℓ² / λ_ℓ` (`(2.17)`). -/
def enstrophySq (x : Fin E.dim → ℝ) : ℝ :=
  ∑ ℓ : Fin E.dim, (x ℓ) ^ 2 / E.lam ℓ

/-- **Equation `(2.17)`**: `|x|_{-1}² ≤ |x|²` for all `x ∈ ℝ^N`. -/
theorem enstrophySq_le_energySq (x : Fin E.dim → ℝ) :
    E.enstrophySq x ≤ E.energySq x := by
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  exact div_le_self (sq_nonneg _) (E.one_le_lam ℓ)

/-- Lower bound `|x|² / λ_{N - 1} ≤ |x|_{-1}²` for all `x ∈ ℝ^N`. -/
theorem energySq_div_topLam_le_enstrophySq (x : Fin E.dim → ℝ) :
    E.energySq x / E.topLam ≤ E.enstrophySq x := by
  rw [energySq, Finset.sum_div]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  exact div_le_div_of_nonneg_left (sq_nonneg _) (E.lam_pos ℓ) (E.lam_le_topLam ℓ)

/-- The constant energy-enstrophy set `𝕏_{u,v} = {x ∈ ℝ^N : |x|² = u ∧ |x|_{-1}² = v}`
(`(2.18)`). -/
def energyEnstrophyManifold (u v : ℝ) : Set (Fin E.dim → ℝ) :=
  {x | E.energySq x = u ∧ E.enstrophySq x = v}

/-- **Erratum check on `(2.18)`**: Whenever `v < u / λ_{N - 1}`, the manifold `𝕏_{u,v}` is empty
(even if `0 < v < u` and `u / v ≠ λ_ℓ` for all `ℓ`). -/
theorem energyEnstrophyManifold_empty_of_lt_div {u v : ℝ} (hv : v < u / E.topLam) :
    E.energyEnstrophyManifold u v = ∅ := by
  ext x
  simp only [energyEnstrophyManifold, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro hu hv_eq
  have hle := E.energySq_div_topLam_le_enstrophySq x
  rw [hu, hv_eq] at hle
  linarith

/-- Concrete counterexample to the literal hypothesis `0 < v < u` and `u / v ≠ λ_ℓ` in `(2.18)`:
for `N = 8` (`n = 4`), `λ_ℓ = ⌊ℓ / 2⌋ + 1 ∈ {1, 2, 3, 4}`, `u = 10`, `v = 1`, we have
`0 < v < u` and `u / v = 10 ≠ λ_ℓ` for all `ℓ`, yet `𝕏_{10, 1} = ∅`. -/
def canonicalSpectrum8 : EnergyEnstrophySpectrum where
  n := 4
  hn := le_rfl
  lam ℓ := ((ℓ.1 / 2 : ℕ) : ℝ) + 1
  lam_zero := by norm_num
  lam_pair i := by
    have hdiv : (2 * i.1) / 2 = (2 * i.1 + 1) / 2 := by omega
    simp only [hdiv]
  lam_pair_strictMono i j hij := by
    have h1 : (2 * i.1) / 2 = i.1 := by omega
    have h2 : (2 * j.1) / 2 = j.1 := by omega
    simp only [h1, h2]
    exact_mod_cast Nat.add_lt_add_right hij 1

theorem errata_2_18_empty_counterexample :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 10 ∧
    (∀ ℓ : Fin canonicalSpectrum8.dim, (10 : ℝ) / 1 ≠ canonicalSpectrum8.lam ℓ) ∧
    canonicalSpectrum8.energyEnstrophyManifold 10 1 = ∅ := by
  refine ⟨zero_lt_one, by norm_num, fun ℓ ↦ ?_, ?_⟩
  · dsimp [canonicalSpectrum8]
    have hlt : ℓ.1 < 8 := ℓ.2
    have hdiv : ℓ.1 / 2 + 1 ≤ 4 := by omega
    have hle : ((ℓ.1 / 2 : ℕ) : ℝ) + 1 ≤ 4 := by exact_mod_cast hdiv
    linarith
  · apply canonicalSpectrum8.energyEnstrophyManifold_empty_of_lt_div
    have htop : canonicalSpectrum8.topLam = 4 := by
      dsimp [canonicalSpectrum8, topLam]
      norm_num
    rw [htop]
    norm_num

/-- **Sharp nonemptiness with all-positive coordinates (`(2.18)`, line 613)**: Whenever
`u / λ_{N - 1} < v < u`, there exists `x⁰ ∈ 𝕏_{u,v}` with `0 < x⁰ ℓ` for every `ℓ : Fin N`. -/
theorem exists_pos_mem_energyEnstrophyManifold {u v : ℝ}
    (hv_lo : u / E.topLam < v) (hv_hi : v < u) :
    ∃ x₀ ∈ E.energyEnstrophyManifold u v, ∀ ℓ : Fin E.dim, 0 < x₀ ℓ := by
  have htop_gt1 : 1 < E.topLam := E.one_lt_topLam
  have htop_pos : 0 < E.topLam := zero_lt_one.trans htop_gt1
  have hu_pos : 0 < u := by
    by_contra hu_le
    push Not at hu_le
    have hmul : u ≤ u / E.topLam := by
      rw [le_div_iff₀ htop_pos]
      nlinarith
    exact lt_irrefl u ((hmul.trans_lt hv_lo).trans hv_hi)
  let N := E.dim
  have hN8 : 8 ≤ N := E.dim_ge_eight
  let midCount : ℕ := N - 4
  have hmid_pos : 0 < (midCount : ℝ) := by
    dsimp [midCount]
    have : 4 ≤ N - 4 := by omega
    exact_mod_cast (by omega : 0 < N - 4)
  let δ₁ : ℝ := v * E.topLam - u
  have hδ₁_pos : 0 < δ₁ := by
    have := (div_lt_iff₀ htop_pos).mp hv_lo
    dsimp [δ₁]
    linarith
  let δ₂ : ℝ := u - v
  have hδ₂_pos : 0 < δ₂ := sub_pos.mpr hv_hi
  let ε : ℝ := min (δ₁ / (2 * (midCount : ℝ) * E.topLam)) (δ₂ / (2 * (midCount : ℝ)))
  have hε_pos : 0 < ε :=
    lt_min (div_pos hδ₁_pos (by positivity)) (div_pos hδ₂_pos (by positivity))
  let midSet : Finset (Fin N) :=
    Finset.univ.filter fun ℓ : Fin N ↦ 2 ≤ ℓ.1 ∧ ℓ.1 < N - 2
  have hmid_card : midSet.card = midCount := by
    have hbij : midSet = (Finset.Ico 2 (N - 2)).attachFin (fun m hm ↦ by
        rw [Finset.mem_Ico] at hm; omega) := by
      ext ℓ
      simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
        Finset.mem_Ico]
    rw [hbij, Finset.card_attachFin, Nat.card_Ico]
    dsimp [midCount]
    omega
  let S_mid : ℝ := ∑ ℓ ∈ midSet, (1 / E.lam ℓ)
  have hS_mid_nonneg : 0 ≤ S_mid :=
    Finset.sum_nonneg fun ℓ _ ↦ div_nonneg zero_le_one (E.lam_pos ℓ).le
  have hS_mid_le : S_mid ≤ (midCount : ℝ) := by
    calc S_mid ≤ ∑ _ℓ ∈ midSet, (1 : ℝ) :=
          Finset.sum_le_sum fun ℓ _ ↦ div_le_one_of_le₀ (E.one_le_lam ℓ) (E.lam_pos ℓ).le
      _ = (midSet.card : ℝ) := by simp
      _ = (midCount : ℝ) := by rw [hmid_card]
  let u' : ℝ := u - (midCount : ℝ) * ε
  let v' : ℝ := v - ε * S_mid
  have hv'_gt : u' / E.topLam < v' := by
    rw [div_lt_iff₀ htop_pos]
    have hε1 : (midCount : ℝ) * ε ≤ δ₁ / (2 * E.topLam) := by
      calc (midCount : ℝ) * ε
          ≤ (midCount : ℝ) * (δ₁ / (2 * (midCount : ℝ) * E.topLam)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hmid_pos.le
        _ = δ₁ / (2 * E.topLam) := by
            field_simp [hmid_pos.ne', htop_pos.ne']
    have hε1' : (midCount : ℝ) * ε * E.topLam ≤ δ₁ / 2 := by
      have := (le_div_iff₀ (mul_pos two_pos htop_pos)).mp hε1
      linarith
    have hε2 : ε * S_mid * E.topLam ≤ (midCount : ℝ) * ε * E.topLam := by
      have : ε * S_mid ≤ (midCount : ℝ) * ε := by
        calc ε * S_mid ≤ ε * (midCount : ℝ) := mul_le_mul_of_nonneg_left hS_mid_le hε_pos.le
          _ = (midCount : ℝ) * ε := mul_comm _ _
      exact mul_le_mul_of_nonneg_right this htop_pos.le
    have hX_nonneg : 0 ≤ (midCount : ℝ) * ε := mul_nonneg hmid_pos.le hε_pos.le
    have hε_le : (midCount : ℝ) * ε ≤ (midCount : ℝ) * ε * E.topLam :=
      le_mul_of_one_le_right hX_nonneg htop_gt1.le
    dsimp [u', v', δ₁] at hε1' hε2 hε_le hX_nonneg ⊢
    ring_nf at hε1' hε2 hε_le hX_nonneg ⊢
    linarith
  have hv'_lt : v' < u' := by
    have hε2 : (midCount : ℝ) * ε ≤ δ₂ / 2 := by
      calc (midCount : ℝ) * ε
          ≤ (midCount : ℝ) * (δ₂ / (2 * (midCount : ℝ))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hmid_pos.le
        _ = δ₂ / 2 := by field_simp [hmid_pos.ne']
    dsimp [u', v', δ₂] at hε2 ⊢
    linarith [mul_nonneg hε_pos.le hS_mid_nonneg]
  let denom : ℝ := 1 - 1 / E.topLam
  have hdenom_pos : 0 < denom := by
    dsimp [denom]
    rw [sub_pos, div_lt_one htop_pos]
    exact htop_gt1
  let B : ℝ := (u' - v') / denom
  let A : ℝ := u' - B
  have hB_pos : 0 < B := div_pos (sub_pos.mpr hv'_lt) hdenom_pos
  have hA_pos : 0 < A := by
    dsimp [A, B]
    rw [sub_pos, div_lt_iff₀ hdenom_pos]
    have hv'_mul := (div_lt_iff₀ htop_pos).mp hv'_gt
    have hmul : u' * denom = u' - u' / E.topLam := by
      dsimp [denom]; ring
    linarith
  let x₀ : Fin E.dim → ℝ := fun ℓ ↦
    if ℓ.1 < 2 then Real.sqrt (A / 2)
    else if ℓ.1 < N - 2 then Real.sqrt ε
    else Real.sqrt (B / 2)
  refine ⟨x₀, ⟨?_, ?_⟩, fun ℓ ↦ ?_⟩
  · dsimp [energySq]
    have hpart : ∀ ℓ : Fin N, (x₀ ℓ) ^ 2 =
        (if ℓ.1 < 2 then A / 2 else 0) +
        (if 2 ≤ ℓ.1 ∧ ℓ.1 < N - 2 then ε else 0) +
        (if N - 2 ≤ ℓ.1 then B / 2 else 0) := by
      intro ℓ
      by_cases h1 : ℓ.1 < 2
      · have hnot1 : ¬ (2 ≤ ℓ.1 ∧ ℓ.1 < N - 2) := by omega
        have hnot2 : ¬ (N - 2 ≤ ℓ.1) := by omega
        simp only [x₀, h1, hnot1, hnot2, ↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ A / 2),
          add_zero]
      · by_cases h2 : ℓ.1 < N - 2
        · have hmid : 2 ≤ ℓ.1 ∧ ℓ.1 < N - 2 := ⟨by omega, h2⟩
          have hnot2 : ¬ (N - 2 ≤ ℓ.1) := by omega
          simp only [x₀, h1, h2, hmid, hnot2, ↓reduceIte, Real.sq_sqrt hε_pos.le, and_self,
            zero_add, add_zero]
        · have htop : N - 2 ≤ ℓ.1 := by omega
          simp only [x₀, h1, h2, htop, ↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ B / 2),
            and_false, zero_add]
    simp_rw [hpart, Finset.sum_add_distrib, ← Finset.sum_filter]
    have hc1 : (Finset.univ.filter fun ℓ : Fin N ↦ ℓ.1 < 2).card = 2 := by
      have hbij : (Finset.univ.filter fun ℓ : Fin N ↦ ℓ.1 < 2) =
          (Finset.range 2).attachFin (fun m hm ↦ by rw [Finset.mem_range] at hm; omega) := by
        ext ℓ; simp [Finset.mem_attachFin]
      rw [hbij, Finset.card_attachFin, Finset.card_range]
    have hc3 : (Finset.univ.filter fun ℓ : Fin N ↦ N - 2 ≤ ℓ.1).card = 2 := by
      have hbij : (Finset.univ.filter fun ℓ : Fin N ↦ N - 2 ≤ ℓ.1) =
          (Finset.Ico (N - 2) N).attachFin (fun m hm ↦ by rw [Finset.mem_Ico] at hm; omega) := by
        ext ℓ; simp [Finset.mem_attachFin]
      rw [hbij, Finset.card_attachFin, Nat.card_Ico]
      omega
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [hc1, hc3]
    have hmid_eq : (Finset.univ.filter fun ℓ : Fin N ↦ 2 ≤ ℓ.1 ∧ ℓ.1 < N - 2) = midSet := rfl
    rw [hmid_eq, hmid_card]
    dsimp [A, u']
    ring
  · dsimp [enstrophySq]
    have hlam01 : ∀ ℓ : Fin N, ℓ.1 < 2 → E.lam ℓ = 1 := by
      intro ℓ hℓ
      rw [E.lam_eq_lam_pairOf ℓ]
      have heq : (⟨2 * (E.pairOf ℓ).1, E.two_mul_pairOf_lt ℓ⟩ : Fin E.dim) =
          ⟨0, by have := E.hn; dsimp [dim]; omega⟩ := by
        ext; dsimp [pairOf]; omega
      rw [heq, E.lam_zero]
    have hlam_top : ∀ ℓ : Fin N, N - 2 ≤ ℓ.1 → E.lam ℓ = E.topLam := by
      intro ℓ hℓ
      rw [E.lam_eq_lam_pairOf ℓ, topLam,
        E.lam_eq_lam_pairOf ⟨E.dim - 1, E.dim_sub_one_lt_dim⟩]
      congr 1
      ext
      dsimp [pairOf, dim, N] at *
      omega
    have hpart : ∀ ℓ : Fin N, (x₀ ℓ) ^ 2 / E.lam ℓ =
        (if ℓ.1 < 2 then A / 2 else 0) +
        (if 2 ≤ ℓ.1 ∧ ℓ.1 < N - 2 then ε * (1 / E.lam ℓ) else 0) +
        (if N - 2 ≤ ℓ.1 then (B / 2) / E.topLam else 0) := by
      intro ℓ
      by_cases h1 : ℓ.1 < 2
      · have hnot1 : ¬ (2 ≤ ℓ.1 ∧ ℓ.1 < N - 2) := by omega
        have hnot2 : ¬ (N - 2 ≤ ℓ.1) := by omega
        simp only [x₀, h1, hnot1, hnot2, ↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ A / 2),
          hlam01 ℓ h1, div_one, add_zero]
      · by_cases h2 : ℓ.1 < N - 2
        · have hmid : 2 ≤ ℓ.1 ∧ ℓ.1 < N - 2 := ⟨by omega, h2⟩
          have hnot2 : ¬ (N - 2 ≤ ℓ.1) := by omega
          simp only [x₀, h1, h2, hmid, hnot2, ↓reduceIte, Real.sq_sqrt hε_pos.le,
            div_eq_mul_inv, one_mul, and_self, zero_add, add_zero]
        · have htop : N - 2 ≤ ℓ.1 := by omega
          simp only [x₀, h1, h2, htop, ↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ B / 2),
            hlam_top ℓ htop, and_false, zero_add]
    simp_rw [hpart, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
    have hc1 : (Finset.univ.filter fun ℓ : Fin N ↦ ℓ.1 < 2).card = 2 := by
      have hbij : (Finset.univ.filter fun ℓ : Fin N ↦ ℓ.1 < 2) =
          (Finset.range 2).attachFin (fun m hm ↦ by rw [Finset.mem_range] at hm; omega) := by
        ext ℓ; simp [Finset.mem_attachFin]
      rw [hbij, Finset.card_attachFin, Finset.card_range]
    have hc3 : (Finset.univ.filter fun ℓ : Fin N ↦ N - 2 ≤ ℓ.1).card = 2 := by
      have hbij : (Finset.univ.filter fun ℓ : Fin N ↦ N - 2 ≤ ℓ.1) =
          (Finset.Ico (N - 2) N).attachFin (fun m hm ↦ by rw [Finset.mem_Ico] at hm; omega) := by
        ext ℓ; simp [Finset.mem_attachFin]
      rw [hbij, Finset.card_attachFin, Nat.card_Ico]
      omega
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [hc1, hc3]
    have hmid_eq : (Finset.univ.filter fun ℓ : Fin N ↦ 2 ≤ ℓ.1 ∧ ℓ.1 < N - 2) = midSet := rfl
    rw [hmid_eq]
    have hAB : A + B / E.topLam = v' := by
      have hB_eq : B * denom = u' - v' := div_mul_cancel₀ _ hdenom_pos.ne'
      have hB_expand : B * denom = B - B / E.topLam := by dsimp [denom]; ring
      dsimp [A]
      linarith
    have hv'_def : v' = v - ε * S_mid := rfl
    have hB_half : (2 : ℝ) * ((B / 2) / E.topLam) = B / E.topLam := by ring
    change (2 : ℝ) * (A / 2) + ε * S_mid + (2 : ℝ) * ((B / 2) / E.topLam) = v
    linarith
  · dsimp [x₀]
    split_ifs <;> positivity

/-! ### Euler-Type Vector Fields `T_J`, Rotations `R_i`, and Identities `(2.19)`–`(2.21)` -/

/-- Ordered triples `𝒥 = {J = (k, ℓ, m) ∈ {0, ..., N - 1}³ : λ_k < λ_ℓ < λ_m}`. -/
@[expose] def Triple : Type :=
  {J : Fin E.dim × Fin E.dim × Fin E.dim // E.lam J.1 < E.lam J.2.1 ∧ E.lam J.2.1 < E.lam J.2.2}

/-- Support `Ĵ = {k, ℓ, m} ⊆ {0, ..., N - 1}` of a triple `J = (k, ℓ, m) ∈ 𝒥`. -/
def tripleSupport (J : E.Triple) : Finset (Fin E.dim) :=
  {J.1.1, J.1.2.1, J.1.2.2}

lemma tripleSupport_nonempty (J : E.Triple) : (E.tripleSupport J).Nonempty :=
  ⟨J.1.1, by simp [tripleSupport]⟩

lemma triple_distinct (J : E.Triple) :
    J.1.1 ≠ J.1.2.1 ∧ J.1.2.1 ≠ J.1.2.2 ∧ J.1.1 ≠ J.1.2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; linarith [J.2.1, congr_arg E.lam h]
  · intro h; linarith [J.2.2, congr_arg E.lam h]
  · intro h; linarith [J.2.1, J.2.2, congr_arg E.lam h]

/-- **Equation `(2.19)`**: Quadratic Euler-type vector field `T_J` attached to
`J = (k, ℓ, m) ∈ 𝒥`. -/
def eulerFieldT (J : E.Triple) (x : Fin E.dim → ℝ) (c : Fin E.dim) : ℝ :=
  let k := J.1.1
  let ℓ := J.1.2.1
  let m := J.1.2.2
  (if c = m then x k * x ℓ * (1 / E.lam k - 1 / E.lam ℓ) else 0) +
  (if c = k then x ℓ * x m * (1 / E.lam ℓ - 1 / E.lam m) else 0) +
  (if c = ℓ then x m * x k * (1 / E.lam m - 1 / E.lam k) else 0)

lemma two_mul_lt_dim (i : Fin E.n) : 2 * i.1 < E.dim := by
  have := i.2; dsimp [dim]; omega

lemma two_mul_add_one_lt_dim (i : Fin E.n) : 2 * i.1 + 1 < E.dim := by
  have := i.2; dsimp [dim]; omega

/-- **Equation `(2.20)`**: Pairwise rotation vector field
`R_i(x) = x_{2i+1} ∂_{2i} - x_{2i} ∂_{2i+1}`. -/
def rotationFieldR (i : Fin E.n) (x : Fin E.dim → ℝ) (c : Fin E.dim) : ℝ :=
  (if c = ⟨2 * i.1, E.two_mul_lt_dim i⟩ then
    x ⟨2 * i.1 + 1, E.two_mul_add_one_lt_dim i⟩ else 0) +
  (if c = ⟨2 * i.1 + 1, E.two_mul_add_one_lt_dim i⟩ then
    -x ⟨2 * i.1, E.two_mul_lt_dim i⟩ else 0)

/-- **Equation `(2.21)` for `T_J`**: `div T_J = 0`, `⟪x, T_J(x)⟫ = 0`, and
`⟪x, T_J(x)⟫_{-1} = 0`. -/
theorem eulerFieldT_identities (J : E.Triple) (x : Fin E.dim → ℝ) :
    (∑ c : Fin E.dim, deriv (fun t ↦ E.eulerFieldT J (Function.update x c t) c) (x c) = 0) ∧
    (∑ c : Fin E.dim, x c * E.eulerFieldT J x c = 0) ∧
    (∑ c : Fin E.dim, (x c / E.lam c) * E.eulerFieldT J x c = 0) := by
  obtain ⟨hkl, hlm, hkm⟩ := E.triple_distinct J
  let k := J.1.1
  let ℓ := J.1.2.1
  let m := J.1.2.2
  refine ⟨?_, ?_, ?_⟩
  · convert Finset.sum_const_zero with c _
    have hconst : (fun t ↦ E.eulerFieldT J (Function.update x c t) c) =
        fun _ ↦ E.eulerFieldT J x c := by
      ext t
      dsimp [eulerFieldT]
      split_ifs with hcm hck hcl <;>
        simp_all [hkl.symm, hlm.symm, hkm.symm, Function.update_of_ne]
    rw [hconst, deriv_const]
  · have hsum : ∀ f : Fin E.dim → ℝ,
        ∑ c : Fin E.dim, f c = f k + f ℓ + f m +
          ∑ c ∈ Finset.univ.filter (fun c ↦ c ≠ k ∧ c ≠ ℓ ∧ c ≠ m), f c := by
      intro f
      have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)
      have h2 := Finset.add_sum_erase (Finset.univ.erase k) f
        (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ ℓ⟩)
      have h3 := Finset.add_sum_erase ((Finset.univ.erase k).erase ℓ) f
        (Finset.mem_erase.mpr ⟨hlm.symm, Finset.mem_erase.mpr ⟨hkm.symm, Finset.mem_univ m⟩⟩)
      have hfilt : ((Finset.univ.erase k).erase ℓ).erase m =
          Finset.univ.filter (fun c ↦ c ≠ k ∧ c ≠ ℓ ∧ c ≠ m) := by
        ext c
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [← h1, ← h2, ← h3, hfilt]
      ring
    rw [hsum]
    have hrest : ∑ c ∈ Finset.univ.filter (fun c ↦ c ≠ k ∧ c ≠ ℓ ∧ c ≠ m),
        x c * E.eulerFieldT J x c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp [eulerFieldT, k, ℓ, m, hc.1, hc.2.1, hc.2.2]
    rw [hrest, add_zero]
    simp [eulerFieldT, k, ℓ, m, hkl, hkl.symm, hlm, hlm.symm, hkm, hkm.symm]
    ring
  · have hsum : ∀ f : Fin E.dim → ℝ,
        ∑ c : Fin E.dim, f c = f k + f ℓ + f m +
          ∑ c ∈ Finset.univ.filter (fun c ↦ c ≠ k ∧ c ≠ ℓ ∧ c ≠ m), f c := by
      intro f
      have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)
      have h2 := Finset.add_sum_erase (Finset.univ.erase k) f
        (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ ℓ⟩)
      have h3 := Finset.add_sum_erase ((Finset.univ.erase k).erase ℓ) f
        (Finset.mem_erase.mpr ⟨hlm.symm, Finset.mem_erase.mpr ⟨hkm.symm, Finset.mem_univ m⟩⟩)
      have hfilt : ((Finset.univ.erase k).erase ℓ).erase m =
          Finset.univ.filter (fun c ↦ c ≠ k ∧ c ≠ ℓ ∧ c ≠ m) := by
        ext c
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [← h1, ← h2, ← h3, hfilt]
      ring
    rw [hsum]
    have hrest : ∑ c ∈ Finset.univ.filter (fun c ↦ c ≠ k ∧ c ≠ ℓ ∧ c ≠ m),
        (x c / E.lam c) * E.eulerFieldT J x c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp [eulerFieldT, k, ℓ, m, hc.1, hc.2.1, hc.2.2]
    rw [hrest, add_zero]
    simp [eulerFieldT, k, ℓ, m, hkl, hkl.symm, hlm, hlm.symm, hkm, hkm.symm]
    ring

/-- **Equation `(2.21)` for `R_i`**: `div R_i = 0`, `⟪x, R_i(x)⟫ = 0`, and
`⟪x, R_i(x)⟫_{-1} = 0`. -/
theorem rotationFieldR_identities (i : Fin E.n) (x : Fin E.dim → ℝ) :
    (∑ c : Fin E.dim, deriv (fun t ↦ E.rotationFieldR i (Function.update x c t) c) (x c) = 0) ∧
    (∑ c : Fin E.dim, x c * E.rotationFieldR i x c = 0) ∧
    (∑ c : Fin E.dim, (x c / E.lam c) * E.rotationFieldR i x c = 0) := by
  let a : Fin E.dim := ⟨2 * i.1, E.two_mul_lt_dim i⟩
  let b : Fin E.dim := ⟨2 * i.1 + 1, E.two_mul_add_one_lt_dim i⟩
  have hab : a ≠ b := by intro h; have := congr_arg Fin.val h; dsimp [a, b] at this; omega
  refine ⟨?_, ?_, ?_⟩
  · convert Finset.sum_const_zero with c _
    have hconst : (fun t ↦ E.rotationFieldR i (Function.update x c t) c) =
        fun _ ↦ E.rotationFieldR i x c := by
      ext t
      dsimp [rotationFieldR]
      split_ifs with hca hcb <;> simp_all [a, b, hab.symm, Function.update_of_ne]
    rw [hconst, deriv_const]
  · have hsum : ∀ f : Fin E.dim → ℝ,
        ∑ c : Fin E.dim, f c = f a + f b +
          ∑ c ∈ Finset.univ.filter (fun c ↦ c ≠ a ∧ c ≠ b), f c := by
      intro f
      have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
      have h2 := Finset.add_sum_erase (Finset.univ.erase a) f
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
      have hfilt : (Finset.univ.erase a).erase b =
          Finset.univ.filter (fun c ↦ c ≠ a ∧ c ≠ b) := by
        ext c
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [← h1, ← h2, hfilt]
      ring
    rw [hsum]
    have hrest : ∑ c ∈ Finset.univ.filter (fun c ↦ c ≠ a ∧ c ≠ b),
        x c * E.rotationFieldR i x c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp [rotationFieldR, a, b, hc.1, hc.2]
    rw [hrest, add_zero]
    simp [rotationFieldR, a, b, hab, hab.symm]
    ring
  · have hsum : ∀ f : Fin E.dim → ℝ,
        ∑ c : Fin E.dim, f c = f a + f b +
          ∑ c ∈ Finset.univ.filter (fun c ↦ c ≠ a ∧ c ≠ b), f c := by
      intro f
      have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
      have h2 := Finset.add_sum_erase (Finset.univ.erase a) f
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
      have hfilt : (Finset.univ.erase a).erase b =
          Finset.univ.filter (fun c ↦ c ≠ a ∧ c ≠ b) := by
        ext c
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [← h1, ← h2, hfilt]
      ring
    rw [hsum]
    have hrest : ∑ c ∈ Finset.univ.filter (fun c ↦ c ≠ a ∧ c ≠ b),
        (x c / E.lam c) * E.rotationFieldR i x c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp [rotationFieldR, a, b, hc.1, hc.2]
    rw [hrest, add_zero]
    have hlam_ab : E.lam a = E.lam b := E.lam_pair i
    simp [rotationFieldR, a, b, hab, hab.symm, hlam_ab]
    ring

/-! ### Support Graph, Conserved Component Energy, and Necessary Condition `(2.24)`–`(2.28)` -/

instance instFintypeTriple : Fintype E.Triple :=
  Subtype.fintype (fun J : Fin E.dim × Fin E.dim × Fin E.dim ↦
    E.lam J.1 < E.lam J.2.1 ∧ E.lam J.2.1 < E.lam J.2.2)

/-- **Equation `(2.24)`**: Drift vector field `ℬ(x) = ∑_{J ∈ 𝒥} s_J T_J(x)` on `ℝ^N`. -/
def driftFieldB (s : E.Triple → ℝ) (x : Fin E.dim → ℝ) (c : Fin E.dim) : ℝ :=
  ∑ J : E.Triple, s J * E.eulerFieldT J x c

/-- Directional derivative `ℬ F(x) = ∑_c (∂_c F(x)) ℬ_c(x)`. -/
def driftDirectional (s : E.Triple → ℝ) (gradF : (Fin E.dim → ℝ) → (Fin E.dim → ℝ))
    (x : Fin E.dim → ℝ) : ℝ :=
  ∑ c : Fin E.dim, gradF x c * E.driftFieldB s x c

/-- Active triples `𝒥^s = {J ∈ 𝒥 : s_J ≠ 0}`. -/
@[expose] def ActiveTriple (s : E.Triple → ℝ) : Type :=
  {J : E.Triple // s J ≠ 0}

instance instFintypeActiveTriple (s : E.Triple → ℝ) : Fintype (E.ActiveTriple s) :=
  Subtype.fintype (fun J : E.Triple ↦ s J ≠ 0)

/-- Support graph on active triples `𝒥^s`: `J ≠ J'` are adjacent iff `Ĵ ∩ Ĵ' ≠ ∅`. -/
def supportGraph (s : E.Triple → ℝ) : SimpleGraph (E.ActiveTriple s) where
  Adj J J' := J ≠ J' ∧ ¬ Disjoint (E.tripleSupport J.1) (E.tripleSupport J'.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Support `S ⊆ {0, ..., N - 1}` of a connected component `C` of `𝒥^s`: the union of `Ĵ` over
all `J ∈ C`. -/
def componentSupport {s : E.Triple → ℝ} (C : (E.supportGraph s).ConnectedComponent) :
    Finset (Fin E.dim) := by
  classical
  exact Finset.univ.biUnion fun J : E.ActiveTriple s ↦
    if (E.supportGraph s).connectedComponentMk J = C then E.tripleSupport J.1 else ∅

lemma tripleSupport_subset_componentSupport {s : E.Triple → ℝ}
    (J : E.ActiveTriple s) :
    E.tripleSupport J.1 ⊆ E.componentSupport ((E.supportGraph s).connectedComponentMk J) := by
  intro a ha
  rw [componentSupport, Finset.mem_biUnion]
  exact ⟨J, Finset.mem_univ J, by simp [ha]⟩

lemma tripleSupport_subset_or_disjoint {s : E.Triple → ℝ}
    (C : (E.supportGraph s).ConnectedComponent) (J : E.ActiveTriple s) :
    E.tripleSupport J.1 ⊆ E.componentSupport C ∨
      Disjoint (E.tripleSupport J.1) (E.componentSupport C) := by
  by_cases hC : (E.supportGraph s).connectedComponentMk J = C
  · left
    rw [← hC]
    exact E.tripleSupport_subset_componentSupport J
  · right
    rw [Finset.disjoint_left]
    intro a haJ haS
    rw [componentSupport, Finset.mem_biUnion] at haS
    obtain ⟨J', _, hJ'⟩ := haS
    by_cases hC' : (E.supportGraph s).connectedComponentMk J' = C
    · simp only [hC', ↓reduceIte] at hJ'
      have hne : J ≠ J' := by
        intro heq
        rw [heq] at hC
        exact hC hC'
      have hadj : (E.supportGraph s).Adj J J' :=
        ⟨hne, Finset.not_disjoint_iff.mpr ⟨a, haJ, hJ'⟩⟩
      exact hC ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hC')
    · simp [hC'] at hJ'

/-- **Equation `(2.27)`**: Component energy `F_S(x) = ∑_{a ∈ S} x_a²`. -/
def componentEnergy (S : Finset (Fin E.dim)) (x : Fin E.dim → ℝ) : ℝ :=
  ∑ a ∈ S, (x a) ^ 2

/-- Gradient `∇ F_S(x)_c = 2 x_c 1_{c ∈ S}` of the component energy `F_S`. -/
def componentEnergyGrad (S : Finset (Fin E.dim)) (x : Fin E.dim → ℝ) (c : Fin E.dim) : ℝ :=
  if c ∈ S then 2 * x c else 0

/-- **Equation `(2.28)`**: For `S = componentSupport C`, `ℬ F_S = 0` everywhere on `ℝ^N`. -/
theorem componentEnergy_drift_zero {s : E.Triple → ℝ}
    (C : (E.supportGraph s).ConnectedComponent) (x : Fin E.dim → ℝ) :
    E.driftDirectional s (E.componentEnergyGrad (E.componentSupport C)) x = 0 := by
  dsimp [driftDirectional, driftFieldB]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun J _ ↦ ?_
  by_cases hs : s J = 0
  · simp [hs]
  · let Ja : E.ActiveTriple s := ⟨J, hs⟩
    rcases E.tripleSupport_subset_or_disjoint C Ja with hsub | hdisj
    · have hid := (E.eulerFieldT_identities J x).2.1
      have hterm : ∀ c : Fin E.dim,
          E.componentEnergyGrad (E.componentSupport C) x c * (s J * E.eulerFieldT J x c) =
          (2 * s J) * (x c * E.eulerFieldT J x c) := by
        intro c
        dsimp [componentEnergyGrad, eulerFieldT]
        by_cases hcS : c ∈ E.componentSupport C
        · simp [hcS]; ring
        · have hnot_mem : c ∉ E.tripleSupport J := fun hmem ↦ hcS (hsub hmem)
          simp only [tripleSupport, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_mem
          simp [hcS, hnot_mem.1, hnot_mem.2.1, hnot_mem.2.2]
      simp_rw [hterm, ← Finset.mul_sum, hid, mul_zero]
    · refine Finset.sum_eq_zero fun c _ ↦ ?_
      dsimp [componentEnergyGrad, eulerFieldT]
      by_cases hcS : c ∈ E.componentSupport C
      · have hnot_mem : c ∉ E.tripleSupport J :=
          Finset.disjoint_right.mp hdisj hcS
        simp only [tripleSupport, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_mem
        simp [hcS, hnot_mem.1, hnot_mem.2.1, hnot_mem.2.2]
      · simp [hcS]

/-- **Equation `(2.28)` `3 × 3` gradient determinant**: For `x⁰` with all coordinates nonzero,
`a, b ∈ S` with `λ_a ≠ λ_b`, and `c ∉ S`, the gradients of `|x|²`, `|x|_{-1}²`, and `F_S(x)`
restricted to `(a, b, c)` have nonzero determinant `x⁰_a x⁰_b x⁰_c (1 / λ_a - 1 / λ_b) ≠ 0`. -/
theorem gradientDet_nonzero {x₀ : Fin E.dim → ℝ} (hx₀ : ∀ ℓ, x₀ ℓ ≠ 0)
    {a b c : Fin E.dim} (hlam : E.lam a ≠ E.lam b) :
    Matrix.det !![x₀ a, x₀ a / E.lam a, x₀ a;
                  x₀ b, x₀ b / E.lam b, x₀ b;
                  x₀ c, x₀ c / E.lam c, 0] ≠ 0 := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  have hfac :
      x₀ a * (x₀ b / E.lam b) * 0 - x₀ a * x₀ b * (x₀ c / E.lam c) -
        x₀ a / E.lam a * x₀ b * 0 + x₀ a / E.lam a * x₀ b * x₀ c +
        x₀ a * x₀ b * (x₀ c / E.lam c) - x₀ a * (x₀ b / E.lam b) * x₀ c =
      x₀ a * x₀ b * x₀ c * (1 / E.lam a - 1 / E.lam b) := by
    ring
  rw [hfac]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (hx₀ a) (hx₀ b)) (hx₀ c)) ?_
  rw [sub_ne_zero, one_div, one_div, ne_eq, _root_.inv_inj]
  exact hlam

/-- Graph-theoretic dichotomy for `(2.26)`: if `𝒥^s` is nonempty and either `𝒥^s` is not
connected or some connected component has support strictly smaller than `{0, ..., N - 1}`, then
there exists a connected component `C` whose support `S = componentSupport C` contains at least
two indices `a, b` with `λ_a < λ_b` and omits at least one index `c ∉ S` (hence `F_S` is a
non-constant smooth function on `𝕏_{u,v}` satisfying `ℬ F_S = 0`). -/
theorem exists_nontrivial_conserved_component {s : E.Triple → ℝ}
    (hne : Nonempty (E.ActiveTriple s))
    (hfail : ¬ (E.supportGraph s).Connected ∨
      ∃ C : (E.supportGraph s).ConnectedComponent, E.componentSupport C ≠ Finset.univ) :
    ∃ (C : (E.supportGraph s).ConnectedComponent) (a b c : Fin E.dim),
      a ∈ E.componentSupport C ∧ b ∈ E.componentSupport C ∧
      E.lam a < E.lam b ∧ c ∉ E.componentSupport C ∧
      ∀ x : Fin E.dim → ℝ,
        E.driftDirectional s (E.componentEnergyGrad (E.componentSupport C)) x = 0 := by
  have hexC : ∃ C : (E.supportGraph s).ConnectedComponent,
      Nonempty C ∧ E.componentSupport C ≠ Finset.univ := by
    rcases hfail with hnot_conn | ⟨C, hC_ne⟩
    · obtain ⟨J₀⟩ := hne
      let C₀ := (E.supportGraph s).connectedComponentMk J₀
      refine ⟨C₀, ⟨⟨J₀, rfl⟩⟩, ?_⟩
      intro huniv
      apply hnot_conn
      have : Nonempty (E.ActiveTriple s) := ⟨J₀⟩
      refine ⟨fun J₁ J₂ ↦ ?_⟩
      have h1 : (E.supportGraph s).connectedComponentMk J₁ = C₀ := by
        rcases E.tripleSupport_subset_or_disjoint C₀ J₁ with _ | hdisj
        · obtain ⟨a, ha⟩ := E.tripleSupport_nonempty J₁.1
          have haS : a ∈ E.componentSupport C₀ := by rw [huniv]; exact Finset.mem_univ a
          rw [componentSupport, Finset.mem_biUnion] at haS
          obtain ⟨J', _, hJ'⟩ := haS
          by_cases hC' : (E.supportGraph s).connectedComponentMk J' = C₀
          · simp only [hC', ↓reduceIte] at hJ'
            by_cases heq : J₁ = J'
            · rw [heq]; exact hC'
            · have hadj : (E.supportGraph s).Adj J₁ J' :=
                ⟨heq, Finset.not_disjoint_iff.mpr ⟨a, ha, hJ'⟩⟩
              exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hC'
          · simp [hC'] at hJ'
        · obtain ⟨a, ha⟩ := E.tripleSupport_nonempty J₁.1
          exfalso
          exact Finset.disjoint_left.mp hdisj ha (by rw [huniv]; exact Finset.mem_univ a)
      have h2 : (E.supportGraph s).connectedComponentMk J₂ = C₀ := by
        rcases E.tripleSupport_subset_or_disjoint C₀ J₂ with _ | hdisj
        · obtain ⟨a, ha⟩ := E.tripleSupport_nonempty J₂.1
          have haS : a ∈ E.componentSupport C₀ := by rw [huniv]; exact Finset.mem_univ a
          rw [componentSupport, Finset.mem_biUnion] at haS
          obtain ⟨J', _, hJ'⟩ := haS
          by_cases hC' : (E.supportGraph s).connectedComponentMk J' = C₀
          · simp only [hC', ↓reduceIte] at hJ'
            by_cases heq : J₂ = J'
            · rw [heq]; exact hC'
            · have hadj : (E.supportGraph s).Adj J₂ J' :=
                ⟨heq, Finset.not_disjoint_iff.mpr ⟨a, ha, hJ'⟩⟩
              exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hC'
          · simp [hC'] at hJ'
        · obtain ⟨a, ha⟩ := E.tripleSupport_nonempty J₂.1
          exfalso
          exact Finset.disjoint_left.mp hdisj ha (by rw [huniv]; exact Finset.mem_univ a)
      exact SimpleGraph.ConnectedComponent.eq.mp (h1.trans h2.symm)
    · obtain ⟨J₀, hJ₀⟩ := C.nonempty_supp
      exact ⟨C, ⟨⟨J₀, hJ₀⟩⟩, hC_ne⟩
  obtain ⟨C, ⟨⟨J₀, hJ₀⟩⟩, hC_ne⟩ := hexC
  have hsub := E.tripleSupport_subset_componentSupport J₀
  have hJ₀_eq : (E.supportGraph s).connectedComponentMk J₀ = C := hJ₀
  rw [hJ₀_eq] at hsub
  have ha_mem : J₀.1.1.1 ∈ E.componentSupport C := hsub (by simp [tripleSupport])
  have hb_mem : J₀.1.1.2.1 ∈ E.componentSupport C := hsub (by simp [tripleSupport])
  have hc_ex : ∃ c : Fin E.dim, c ∉ E.componentSupport C := by
    by_contra hall
    push Not at hall
    apply hC_ne
    ext c
    simp [hall c]
  obtain ⟨c, hc_not⟩ := hc_ex
  exact ⟨C, J₀.1.1.1, J₀.1.1.2.1, c, ha_mem, hb_mem, J₀.1.2.1, hc_not,
    fun x ↦ E.componentEnergy_drift_zero C x⟩

/-- **Example 3 (`(2.26)`–`(2.28)`)**: Whenever `u / λ_{N - 1} < v < u`, `a, b ∈ S` with
`λ_a < λ_b`, and `c ∉ S`, the conserved component energy `F_S(x) = ∑_{i ∈ S} x_i²` is
non-constant on `𝕏_{u,v}` (`∃ x₀ ∈ 𝕏_{u,v}, ∃ x₁ ∈ 𝕏_{u,v}, F_S x₀ ≠ F_S x₁`). In particular,
its zero-mean projection is a nonzero `H¹` element in `ker ℬ`, so by Theorem 1.4
(`tendsto_relaxationTimeAvg_atTop_iff`), `lim_{a → ∞} \overline{τ}_{rel}(a) = 0` cannot hold
when `𝒥^s` is disconnected or has support strictly smaller than `{0, ..., N - 1}`. -/
theorem componentEnergy_nonconst_on_manifold {u v : ℝ}
    (hv_lo : u / E.topLam < v) (hv_hi : v < u)
    {S : Finset (Fin E.dim)} {a b c : Fin E.dim}
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∉ S) (hlam : E.lam a < E.lam b) :
    ∃ x₀ ∈ E.energyEnstrophyManifold u v, ∃ x₁ ∈ E.energyEnstrophyManifold u v,
      E.componentEnergy S x₀ ≠ E.componentEnergy S x₁ := by
  obtain ⟨x₀, hx₀_mem, hx₀_pos⟩ := E.exists_pos_mem_energyEnstrophyManifold hv_lo hv_hi
  have hab : a ≠ b := fun h ↦ by rw [h] at hlam; exact lt_irrefl _ hlam
  have hac : a ≠ c := fun h ↦ hcS (h ▸ haS)
  have hbc : b ≠ c := fun h ↦ hcS (h ▸ hbS)
  have hla : 0 < E.lam a := E.lam_pos a
  have hlb : 0 < E.lam b := E.lam_pos b
  have hlc : 0 < E.lam c := E.lam_pos c
  let Δ : ℝ := 1 / E.lam a - 1 / E.lam b
  have hΔ_pos : 0 < Δ := sub_pos.mpr (one_div_lt_one_div_of_lt hla hlam)
  let α_a : ℝ := (1 / E.lam b - 1 / E.lam c) / Δ
  let α_b : ℝ := (1 / E.lam c - 1 / E.lam a) / Δ
  have hα_sum : α_a + α_b + 1 = 0 := by
    dsimp [α_a, α_b, Δ]
    field_simp [hΔ_pos.ne']
    ring
  have hα_enst : α_a / E.lam a + α_b / E.lam b + 1 / E.lam c = 0 := by
    dsimp [α_a, α_b, Δ]
    field_simp [hΔ_pos.ne', hla.ne', hlb.ne', hlc.ne']
    ring
  let M_scale : ℝ := |α_a| + |α_b| + 1
  have hM_pos : 0 < M_scale := by positivity
  let minSq : ℝ := min ((x₀ a) ^ 2) ((x₀ b) ^ 2)
  have hminSq_pos : 0 < minSq := lt_min (sq_pos_of_pos (hx₀_pos a)) (sq_pos_of_pos (hx₀_pos b))
  let δ : ℝ := minSq / (2 * M_scale)
  have hδ_pos : 0 < δ := div_pos hminSq_pos (by positivity)
  have hδ_le_a : δ * |α_a| < (x₀ a) ^ 2 := by
    have h1 : δ * |α_a| ≤ δ * M_scale :=
      mul_le_mul_of_nonneg_left (by dsimp [M_scale]; linarith [abs_nonneg α_b]) hδ_pos.le
    have h2 : δ * M_scale = minSq / 2 := by
      dsimp [δ]; field_simp [hM_pos.ne']
    have h3 : minSq / 2 < (x₀ a) ^ 2 := by
      have := min_le_left ((x₀ a) ^ 2) ((x₀ b) ^ 2)
      linarith [sq_pos_of_pos (hx₀_pos a)]
    linarith
  have hδ_le_b : δ * |α_b| < (x₀ b) ^ 2 := by
    have h1 : δ * |α_b| ≤ δ * M_scale :=
      mul_le_mul_of_nonneg_left (by dsimp [M_scale]; linarith [abs_nonneg α_a]) hδ_pos.le
    have h2 : δ * M_scale = minSq / 2 := by
      dsimp [δ]; field_simp [hM_pos.ne']
    have h3 : minSq / 2 < (x₀ b) ^ 2 := by
      have := min_le_right ((x₀ a) ^ 2) ((x₀ b) ^ 2)
      linarith [sq_pos_of_pos (hx₀_pos b)]
    linarith
  let sq₁ : Fin E.dim → ℝ := fun ℓ ↦
    if ℓ = a then (x₀ a) ^ 2 + δ * α_a
    else if ℓ = b then (x₀ b) ^ 2 + δ * α_b
    else if ℓ = c then (x₀ c) ^ 2 + δ
    else (x₀ ℓ) ^ 2
  have hsq₁_nonneg : ∀ ℓ, 0 ≤ sq₁ ℓ := by
    intro ℓ
    dsimp [sq₁]
    split_ifs with ha hb hc
    · have := neg_abs_le α_a
      nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le α_a) hδ_pos.le]
    · have := neg_abs_le α_b
      nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le α_b) hδ_pos.le]
    · positivity
    · exact sq_nonneg _
  let x₁ : Fin E.dim → ℝ := fun ℓ ↦ Real.sqrt (sq₁ ℓ)
  have hx₁_sq : ∀ ℓ, (x₁ ℓ) ^ 2 = (x₀ ℓ) ^ 2 +
      (if ℓ = a then δ * α_a else 0) +
      (if ℓ = b then δ * α_b else 0) +
      (if ℓ = c then δ else 0) := by
    intro ℓ
    dsimp [x₁]
    rw [Real.sq_sqrt (hsq₁_nonneg ℓ)]
    dsimp [sq₁]
    split_ifs with ha hb hc <;> simp_all [hab.symm, hac.symm, hbc.symm]
  have hx₀_e : ∑ ℓ : Fin E.dim, (x₀ ℓ) ^ 2 = u := hx₀_mem.1
  have hx₀_v : ∑ ℓ : Fin E.dim, (x₀ ℓ) ^ 2 / E.lam ℓ = v := hx₀_mem.2
  refine ⟨x₀, hx₀_mem, x₁, ⟨?_, ?_⟩, ?_⟩
  · dsimp [energySq]
    simp only [hx₁_sq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linear_combination hx₀_e + δ * hα_sum
  · dsimp [enstrophySq]
    have hdiv_eq : ∀ ℓ : Fin E.dim, (x₁ ℓ) ^ 2 / E.lam ℓ = (x₀ ℓ) ^ 2 / E.lam ℓ +
        (if ℓ = a then δ * (α_a / E.lam a) else 0) +
        (if ℓ = b then δ * (α_b / E.lam b) else 0) +
        (if ℓ = c then δ * (1 / E.lam c) else 0) := by
      intro ℓ
      rw [hx₁_sq ℓ]
      split_ifs with ha hb hc <;> subst_vars <;> ring
    simp only [hdiv_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linear_combination hx₀_v + δ * hα_enst
  · dsimp [componentEnergy]
    simp only [hx₁_sq, Finset.sum_add_distrib, Finset.sum_ite_eq', haS, hbS, hcS, ↓reduceIte]
    have hmul : δ * α_a + δ * α_b = -δ := by linear_combination δ * hα_sum
    linarith

end EnergyEnstrophySpectrum

end Papers.arxiv_2610_12425

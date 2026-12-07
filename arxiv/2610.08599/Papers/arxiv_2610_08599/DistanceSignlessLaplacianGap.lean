module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mandal, Pallabi Manna, "The
   Distance Laplacian and Distance Signless Laplacian Spectra of $\mathcal{C}$-Graphs",
   arXiv:2610.08599, https://arxiv.org/abs/2610.08599. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2610_08599.CGraph
public import Papers.arxiv_2610_08599.DiameterAndMaster
public import Papers.arxiv_2610_08599.DistanceSignlessLaplacian

import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Distance Signless Laplacian Spectral Bounds and Eigenvalue-Free Interval

This module formalizes Section 4.5 (`sec:DQgap`) of `arXiv:2610.08599`, establishing spectral
enclosures, simplicity of the Perron eigenvalue, and the eigenvalue-free gap
`(2 * Tr_min(G), μ_max(D^Q(G)))` for connected $\mathcal{C}$-graphs `cGraph α` as well as
general finite connected graphs of diameter at most `2`:

1. **Geršgorin spectral enclosure (`thm:DQgershgorin`)**: row off-diagonal sums of
   `G.distSignlessLapMatrix ℝ` equal vertex transmissions `G.transmission u`, placing every
   characteristic root in `[0, 2 * G.maxTransmission]` and bounding
   `G.distSignlessLapSpectralRadius ≤ 2 * G.maxTransmission`.
2. **Perron–Frobenius quotient lower bound (`thm:DQperron`)**:
   `2 * Tr_min(cGraph α) ≤ ρ_Q(cGraph α)` via the entrywise nonnegative quotient matrix
   `distSignlessQuotient α` and Collatz–Wielandt domination on the all-ones vector.
3. **Diameter-2 transmission ratio bound (`lem:Trbound`)**: for every finite connected graph `G`
   with `G.diam ≤ 2`, `G.maxTransmission ≤ 2 * minTransmission G`, specialized to `cGraph α`.
4. **Local eigenvalue upper bound (`prop:localbound`)**: every local twin eigenvalue
   `distSignlessLocalEig α i` of a connected $\mathcal{C}$-graph satisfies
   `distSignlessLocalEig α i < 2 * minTransmission (cGraph α)`.
5. **Eigenvalue-free interval (`thm:DQgapthm`)**: for every finite connected graph `G` with
   `G.diam ≤ 2`, intersecting the span of the Perron and `k`-th orthonormal eigenvectors with
   `zeroSumSubspace V` and applying `D^Q(G) = (2n - 4) I + 2 J - Q(G)` bounds every non-maximal
   eigenvalue by `2 * |V| - 4 < 2 * minTransmission G`, yielding simplicity of the spectral radius,
   `θ < 2 * minTransmission (cGraph α)` for all non-maximal roots, and root-freeness of
   `Set.Ioo (2 * minTransmission (cGraph α)) (cGraph α).distSignlessLapSpectralRadius`.
6. **Worked example**: exact `minTransmission = 11`, `maxTransmission = 17`, spectral bounds
   `[22, 34]`, non-maximal bound `≤ 18 < 22`, and gap `(22, ρ_Q)` for `C(4, 3, 2, 2)`.

## Main declarations

- `offDiagRowSum_distSignlessLapMatrix`, `isRoot_charpoly_distSignlessLapMatrix_mem_Icc`,
  `distSignlessLapSpectralRadius_le_two_mul_maxTransmission`,
  `distSignlessLap_eigenvalues_cGraph_mem_Icc`,
  `distSignlessLapSpectralRadius_cGraph_le_two_mul_maxTransmission`
- `two_mul_minTransmission_le_distSignlessLapSpectralRadius`
- `maxTransmission_le_two_mul_minTransmission`, `maxTransmission_cGraph_le_two_mul_minTransmission`
- `distSignlessLocalEig_lt_two_mul_minTransmission`
- `card_sub_one_le_minTransmission_of_diam_le_two`,
  `two_mul_card_sub_four_lt_two_mul_minTransmission_of_diam_le_two`,
  `distSignlessLap_eigenvalues₀_le_two_mul_sub_four_of_diam_le_two`,
  `distSignlessLap_nonMax_eigenvalue_le_two_mul_sub_four_of_diam_le_two`,
  `two_mul_minTransmission_le_distSignlessLapSpectralRadius_of_nonempty`,
  `count_distSignlessLapSpectralRadius_eq_one`,
  `distSignlessLap_nonMax_eigenvalue_lt_two_mul_minTransmission`,
  `distSignlessLap_nonMax_eigenvalue_le_two_mul_minTransmission`,
  `distSignlessLap_eigenvalue_free_Ioo`
- `ex_4_3_2_2_min_max_transmission`, `ex_4_3_2_2_distSignlessLap_gap`

## Source correspondence

- `ArXiv.tex` (`arXiv:2610.08599`):
  - Theorem 4.7 (`ArXiv.tex:445–451`):
    `offDiagRowSum_distSignlessLapMatrix`, `isRoot_charpoly_distSignlessLapMatrix_mem_Icc`,
    `distSignlessLapSpectralRadius_le_two_mul_maxTransmission`,
    `distSignlessLap_eigenvalues_cGraph_mem_Icc`,
    `distSignlessLapSpectralRadius_cGraph_le_two_mul_maxTransmission`.
  - Theorem 4.8 (`ArXiv.tex:453–459`):
    `two_mul_minTransmission_le_distSignlessLapSpectralRadius`.
  - Lemma 4.9 (`ArXiv.tex:461–471`):
    `maxTransmission_le_two_mul_minTransmission`,
    `maxTransmission_cGraph_le_two_mul_minTransmission`.
  - Proposition 4.10 (`ArXiv.tex:473–479`):
    `distSignlessLocalEig_lt_two_mul_minTransmission`.
  - Theorem 4.11 (`ArXiv.tex:482–488`):
    `distSignlessLap_eigenvalues₀_le_two_mul_sub_four_of_diam_le_two`,
    `distSignlessLap_nonMax_eigenvalue_le_two_mul_sub_four_of_diam_le_two`,
    `count_distSignlessLapSpectralRadius_eq_one`,
    `distSignlessLap_nonMax_eigenvalue_lt_two_mul_minTransmission`,
    `distSignlessLap_nonMax_eigenvalue_le_two_mul_minTransmission`,
    `distSignlessLap_eigenvalue_free_Ioo`.
  - Example 4.12 (`ArXiv.tex:490–492`):
    `ex_4_3_2_2_min_max_transmission`, `ex_4_3_2_2_distSignlessLap_gap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08599

open scoped Matrix Polynomial

/-! ### 1. Geršgorin Spectral Enclosure (`thm:DQgershgorin`) -/

section GershgorinEnclosure

open SimpleGraph

/-- Each off-diagonal row sum of `G.distSignlessLapMatrix ℝ` equals the vertex transmission
`(G.transmission u : ℝ)`. -/
theorem offDiagRowSum_distSignlessLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V) :
    Matrix.offDiagRowSum (G.distSignlessLapMatrix ℝ) u = (G.transmission u : ℝ) := by
  rw [Matrix.offDiagRowSum_def]
  have hcongr :
      ∑ v ∈ Finset.univ.erase u, ‖G.distSignlessLapMatrix ℝ u v‖ =
        ∑ v ∈ Finset.univ.erase u, (G.dist u v : ℝ) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
    rw [distSignlessLapMatrix_apply_ne G ℝ huv, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rw [hcongr, transmission_def, Nat.cast_sum,
    ← Finset.add_sum_erase (s := Finset.univ)
      (f := fun v : V ↦ (G.dist u v : ℝ)) (a := u) (Finset.mem_univ u),
    dist_self, Nat.cast_zero, zero_add]

/-- For every finite simple graph `G`, every real root of `(G.distSignlessLapMatrix ℝ).charpoly`
lies in `Set.Icc 0 (2 * (G.maxTransmission : ℝ))`. -/
theorem isRoot_charpoly_distSignlessLapMatrix_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {μ : ℝ} (hμ : (G.distSignlessLapMatrix ℝ).charpoly.IsRoot μ) :
    μ ∈ Set.Icc (0 : ℝ) (2 * (G.maxTransmission : ℝ)) := by
  have hmem := Matrix.isRoot_charpoly_mem_iUnion_gershgorinDisc hμ
  rw [Set.mem_iUnion] at hmem
  obtain ⟨u, hu⟩ := hmem
  rw [Matrix.mem_gershgorinDisc_iff, distSignlessLapMatrix_apply_eq,
    offDiagRowSum_distSignlessLapMatrix, Real.norm_eq_abs, abs_le] at hu
  have htr : (G.transmission u : ℝ) ≤ (G.maxTransmission : ℝ) :=
    Nat.cast_le.mpr (G.transmission_le_maxTransmission u)
  exact ⟨by linarith, by linarith⟩

/-- For every finite simple graph `G`, `G.distSignlessLapSpectralRadius ≤ 2 * G.maxTransmission`. -/
theorem distSignlessLapSpectralRadius_le_two_mul_maxTransmission {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.distSignlessLapSpectralRadius ≤ 2 * (G.maxTransmission : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [G.distSignlessLapSpectralRadius_isEmpty]
    positivity
  · have hroot : (G.distSignlessLapMatrix ℝ).charpoly.IsRoot G.distSignlessLapSpectralRadius := by
      let hH := G.isHermitian_distSignlessLapMatrix ℝ
      let i₀ : V :=
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) ⟨0, Fintype.card_pos⟩
      have hspec : G.distSignlessLapSpectralRadius = hH.eigenvalues i₀ := by
        rw [G.distSignlessLapSpectralRadius_eq_maxEigenvalue,
          (G.isSymm_distSignlessLapMatrix ℝ).maxEigenvalue_eq_eigenvalues₀_zero]
        simp [Matrix.IsHermitian.eigenvalues, i₀]
      rw [hspec, ← Matrix.mem_spectrum_iff_isRoot_charpoly]
      exact hH.eigenvalues_mem_spectrum_real i₀
    exact (isRoot_charpoly_distSignlessLapMatrix_mem_Icc G hroot).2

/-- **Theorem (`thm:DQgershgorin`, root form)**: every root of
`((cGraph α).distSignlessLapMatrix ℝ).charpoly` lies in
`Set.Icc 0 (2 * ((cGraph α).maxTransmission : ℝ))`. -/
theorem distSignlessLap_eigenvalues_cGraph_mem_Icc {m : ℕ} (α : Fin m → ℕ) {μ : ℝ}
    (hμ : μ ∈ ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots) :
    μ ∈ Set.Icc (0 : ℝ) (2 * ((cGraph α).maxTransmission : ℝ)) :=
  isRoot_charpoly_distSignlessLapMatrix_mem_Icc (cGraph α) (Polynomial.isRoot_of_mem_roots hμ)

/-- **Theorem (`thm:DQgershgorin`, spectral radius form)**:
`(cGraph α).distSignlessLapSpectralRadius ≤ 2 * ((cGraph α).maxTransmission : ℝ)`. -/
theorem distSignlessLapSpectralRadius_cGraph_le_two_mul_maxTransmission {m : ℕ} (α : Fin m → ℕ) :
    (cGraph α).distSignlessLapSpectralRadius ≤ 2 * ((cGraph α).maxTransmission : ℝ) :=
  distSignlessLapSpectralRadius_le_two_mul_maxTransmission (cGraph α)

end GershgorinEnclosure

/-! ### 2. Perron–Frobenius Quotient Lower Bound (`thm:DQperron`) -/

section PerronLowerBound

open SimpleGraph

/-- **Theorem (`thm:DQperron`)**: for every connected $\mathcal{C}$-graph `cGraph α` (`2 ≤ m`,
`Even m`, `∀ k, 1 ≤ α k`), the quotient matrix `distSignlessQuotient α` yields
`2 * (minTransmission (cGraph α) : ℝ) ≤ (cGraph α).distSignlessLapSpectralRadius`. -/
theorem two_mul_minTransmission_le_distSignlessLapSpectralRadius {m : ℕ} (hm2 : 2 ≤ m)
    (hm : Even m) {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) :
    2 * (minTransmission (cGraph α) : ℝ) ≤ (cGraph α).distSignlessLapSpectralRadius := by
  have hmpos : 0 < m := by omega
  have hne_m : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
  have hle_row :
      (2 * (minTransmission (cGraph α) : ℝ)) • (1 : Fin m → ℝ) ≤
        distSignlessQuotient α *ᵥ (1 : Fin m → ℝ) := by
    intro i
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Matrix.mulVec, dotProduct]
    rw [sum_distSignlessQuotient_row hm hα i, ← transmission_cGraph hm2 hm hα i ⟨0, hα i⟩]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (minTransmission_le (cGraph α) ⟨i, ⟨0, hα i⟩⟩)) zero_le_two
  have hone_nn : (0 : Fin m → ℝ) ≤ (1 : Fin m → ℝ) := fun _ ↦ zero_le_one
  have hone_ne : (1 : Fin m → ℝ) ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 ⟨0, hmpos⟩
    simp at hval
  have hspec_ge := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec
    (distSignlessQuotient_nonneg α) hone_nn hone_ne hle_row
  obtain ⟨r, hr0, hρ, v, -, hv_ne, hQv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (distSignlessQuotient_nonneg α)
  rw [hρ] at hspec_ge
  have hr_ge : 2 * (minTransmission (cGraph α) : ℝ) ≤ r :=
    (ENNReal.ofReal_le_ofReal_iff hr0).mp hspec_ge
  have hr_qroot : (distSignlessQuotient α).charpoly.IsRoot r := by
    rw [← Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hQv⟩
  have hr_groot : ((cGraph α).distSignlessLapMatrix ℝ).charpoly.IsRoot r :=
    isRoot_charpoly_distSignlessLapMatrix_of_quotient hm2 hm hα hr_qroot
  have hne_v : Nonempty (Σ i : Fin m, Fin (α i)) := ⟨⟨⟨0, hmpos⟩, ⟨0, hα ⟨0, hmpos⟩⟩⟩⟩
  have hr_le : r ≤ (cGraph α).distSignlessLapSpectralRadius := by
    let hH := (cGraph α).isHermitian_distSignlessLapMatrix ℝ
    have hmem : r ∈ ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots :=
      (Polynomial.mem_roots ((cGraph α).distSignlessLapMatrix ℝ).charpoly_monic.ne_zero).mpr
        hr_groot
    rw [hH.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map] at hmem
    obtain ⟨k, _, hk⟩ := hmem
    have hk_eq : hH.eigenvalues₀ k = r := by simpa using hk
    have hle0 : hH.eigenvalues₀ k ≤ hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hH.eigenvalues₀_antitone (Fin.zero_le k)
    rw [(cGraph α).distSignlessLapSpectralRadius_eq_maxEigenvalue,
      ((cGraph α).isSymm_distSignlessLapMatrix ℝ).maxEigenvalue_eq_eigenvalues₀_zero]
    exact hk_eq ▸ hle0
  exact hr_ge.trans hr_le

end PerronLowerBound

/-! ### 3. Diameter-2 Transmission Bound (`lem:Trbound`) and Local Bound (`prop:localbound`) -/

section TransmissionAndLocalBounds

open SimpleGraph

/-- **Lemma (`lem:Trbound`)**: for every finite connected graph `G` with `G.diam ≤ 2`,
`G.maxTransmission ≤ 2 * minTransmission G`. -/
theorem maxTransmission_le_two_mul_minTransmission {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hdiam : G.diam ≤ 2) :
    G.maxTransmission ≤ 2 * minTransmission G := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, hu⟩ := G.exists_transmission_eq_maxTransmission
  obtain ⟨v, hv⟩ := exists_transmission_eq_minTransmission G
  rw [← hu, ← hv, transmission_eq_two_mul_sub_degree_of_diam_le_two hconn hdiam u,
    transmission_eq_two_mul_sub_degree_of_diam_le_two hconn hdiam v]
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  have hdeg_v : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  omega

/-- Specialization of `lem:Trbound` to connected $\mathcal{C}$-graphs `cGraph α` (`2 ≤ m`,
`Even m`, `∀ k, 1 ≤ α k`). -/
theorem maxTransmission_cGraph_le_two_mul_minTransmission {m : ℕ} (hm2 : 2 ≤ m)
    (hm : Even m) {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) :
    (cGraph α).maxTransmission ≤ 2 * minTransmission (cGraph α) :=
  have hconn := connected_cGraph hm2 hm hα
  maxTransmission_le_two_mul_minTransmission hconn
    (diam_le_two_of_connected_isCograph hconn (isCograph_cGraph α))

/-- **Proposition (`prop:localbound`)**: for every connected $\mathcal{C}$-graph `cGraph α`
(`2 ≤ m`, `Even m`, `∀ k, 1 ≤ α k`), every local twin eigenvalue satisfies
`distSignlessLocalEig α i < 2 * (minTransmission (cGraph α) : ℝ)`. -/
theorem distSignlessLocalEig_lt_two_mul_minTransmission {m : ℕ} (hm2 : 2 ≤ m)
    (hm : Even m) {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) (i : Fin m) :
    distSignlessLocalEig α i < 2 * (minTransmission (cGraph α) : ℝ) := by
  have htr_le : blockTransmission α i ≤ (cGraph α).maxTransmission := by
    rw [← transmission_cGraph hm2 hm hα i ⟨0, hα i⟩]
    exact (cGraph α).transmission_le_maxTransmission ⟨i, ⟨0, hα i⟩⟩
  have hmax_le : (cGraph α).maxTransmission ≤ 2 * minTransmission (cGraph α) :=
    maxTransmission_cGraph_le_two_mul_minTransmission hm2 hm hα
  have htr_real : (blockTransmission α i : ℝ) ≤ 2 * (minTransmission (cGraph α) : ℝ) := by
    exact_mod_cast htr_le.trans hmax_le
  rw [distSignlessLocalEig_def]
  split_ifs <;> linarith

end TransmissionAndLocalBounds

/-! ### 4. Eigenvalue-Free Interval (`thm:DQgapthm`) -/

section EigenvalueFreeGap

open SimpleGraph

/-- In a finite connected graph `G` with `G.diam ≤ 2`, every vertex transmission is at least
`Fintype.card V - 1`, so `Fintype.card V - 1 ≤ minTransmission G`. -/
theorem card_sub_one_le_minTransmission_of_diam_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hdiam : G.diam ≤ 2) :
    Fintype.card V - 1 ≤ minTransmission G := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, hv⟩ := exists_transmission_eq_minTransmission G
  have htr := transmission_eq_two_mul_sub_degree_of_diam_le_two hconn hdiam v
  have hdeg : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  omega

/-- For every finite connected graph `G` with `G.diam ≤ 2`,
`2 * (Fintype.card V : ℝ) - 4 < 2 * (minTransmission G : ℝ)`. -/
theorem two_mul_card_sub_four_lt_two_mul_minTransmission_of_diam_le_two {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) (hdiam : G.diam ≤ 2) :
    2 * (Fintype.card V : ℝ) - 4 < 2 * (minTransmission G : ℝ) := by
  have : Nonempty V := hconn.nonempty
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  have hle : Fintype.card V - 1 ≤ minTransmission G :=
    card_sub_one_le_minTransmission_of_diam_le_two hconn hdiam
  have hle_real : (Fintype.card V : ℝ) - 1 ≤ (minTransmission G : ℝ) := by
    have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (minTransmission G : ℝ) :=
      Nat.cast_le.mpr hle
    rwa [Nat.cast_sub hcard, Nat.cast_one] at hcast
  linarith

/-- Unconditional diameter-`≤ 2` spectral gap bound (ordered eigenvalue form): for any finite
connected graph `G` with `G.diam ≤ 2` and any `k` with `0 < k.1`, the `k`-th eigenvalue
`eigenvalues₀ k` of `G.distSignlessLapMatrix ℝ` is at most `2 * Fintype.card V - 4`. -/
theorem distSignlessLap_eigenvalues₀_le_two_mul_sub_four_of_diam_le_two
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdiam : G.diam ≤ 2) {k : Fin (Fintype.card V)} (hk : 0 < k.1) :
    (G.isHermitian_distSignlessLapMatrix ℝ).eigenvalues₀ k ≤
      2 * (Fintype.card V : ℝ) - 4 := by
  classical
  let M := G.distSignlessLapMatrix ℝ
  let hH := G.isHermitian_distSignlessLapMatrix ℝ
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let k₀ : Fin (Fintype.card V) := ⟨0, Nat.lt_trans hk k.isLt⟩
  have hk₀_ne : k₀ ≠ k := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [k₀] at hv
    omega
  let i₀ : V := e k₀
  let iₖ : V := e k
  have hi_ne : i₀ ≠ iₖ := e.injective.ne hk₀_ne
  let v₀ : V → ℝ := ⇑(hH.eigenvectorBasis i₀)
  let vₖ : V → ℝ := ⇑(hH.eigenvectorBasis iₖ)
  have hv₀_eig : M *ᵥ v₀ = hH.eigenvalues₀ k₀ • v₀ := by
    have h := hH.mulVec_eigenvectorBasis i₀
    dsimp [v₀, i₀, e, Matrix.IsHermitian.eigenvalues] at h
    rwa [Equiv.symm_apply_apply] at h
  have hvₖ_eig : M *ᵥ vₖ = hH.eigenvalues₀ k • vₖ := by
    have h := hH.mulVec_eigenvectorBasis iₖ
    dsimp [vₖ, iₖ, e, Matrix.IsHermitian.eigenvalues] at h
    rwa [Equiv.symm_apply_apply] at h
  have hdot_basis : ∀ a b : V,
      (⇑(hH.eigenvectorBasis a) : V → ℝ) ⬝ᵥ ⇑(hH.eigenvectorBasis b) =
        if a = b then 1 else 0 := fun a b ↦ by
    have h := (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) b a
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    simpa [eq_comm] using h
  have hv₀₀ : v₀ ⬝ᵥ v₀ = 1 := by simpa [v₀] using hdot_basis i₀ i₀
  have hvₖₖ : vₖ ⬝ᵥ vₖ = 1 := by simpa [vₖ] using hdot_basis iₖ iₖ
  have hv₀ₖ : v₀ ⬝ᵥ vₖ = 0 := by simpa [v₀, vₖ, hi_ne] using hdot_basis i₀ iₖ
  have hvₖ₀ : vₖ ⬝ᵥ v₀ = 0 := by simpa [v₀, vₖ, hi_ne.symm] using hdot_basis iₖ i₀
  let s₀ : ℝ := ∑ u : V, v₀ u
  let sₖ : ℝ := ∑ u : V, vₖ u
  have hlam_le : hH.eigenvalues₀ k ≤ hH.eigenvalues₀ k₀ :=
    hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
  have hx_exists : ∃ x : V → ℝ, x ∈ zeroSumSubspace V ∧ 0 < x ⬝ᵥ x ∧
      hH.eigenvalues₀ k * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
    by_cases hzero : s₀ = 0 ∧ sₖ = 0
    · refine ⟨vₖ, ?_, ?_, ?_⟩
      · rw [mem_zeroSumSubspace_iff]
        exact hzero.2
      · rw [hvₖₖ]
        exact zero_lt_one
      · rw [hvₖ_eig, dotProduct_smul, smul_eq_mul]
    · let x : V → ℝ := sₖ • v₀ - s₀ • vₖ
      have hxx : x ⬝ᵥ x = sₖ ^ 2 + s₀ ^ 2 := by
        simp only [x, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hv₀₀, hvₖₖ, hv₀ₖ, hvₖ₀]
        ring
      refine ⟨x, ?_, ?_, ?_⟩
      · rw [mem_zeroSumSubspace_iff]
        simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        change sₖ * s₀ - s₀ * sₖ = 0
        ring
      · rw [hxx]
        by_cases hs₀ : s₀ = 0
        · have hsₖ : sₖ ≠ 0 := fun h ↦ hzero ⟨hs₀, h⟩
          positivity
        · positivity
      · have hMx : M *ᵥ x =
            (sₖ * hH.eigenvalues₀ k₀) • v₀ - (s₀ * hH.eigenvalues₀ k) • vₖ := by
          simp only [x, Matrix.mulVec_sub, Matrix.mulVec_smul, hv₀_eig, hvₖ_eig, smul_smul]
        have hxMx : x ⬝ᵥ (M *ᵥ x) =
            sₖ ^ 2 * hH.eigenvalues₀ k₀ + s₀ ^ 2 * hH.eigenvalues₀ k := by
          rw [hMx]
          simp only [x, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, hv₀₀, hvₖₖ, hv₀ₖ, hvₖ₀]
          ring
        rw [hxx, hxMx]
        nlinarith [sq_nonneg sₖ, hlam_le]
  obtain ⟨x, hx_zero, hx_pos, hlo⟩ := hx_exists
  have hJ : (Matrix.of (fun _ _ : V ↦ (1 : ℝ))) *ᵥ x = 0 := by
    ext u
    rw [mem_zeroSumSubspace_iff] at hx_zero
    simp [Matrix.mulVec, dotProduct, hx_zero]
  have hDQ := distSignlessLapMatrix_eq_sub_signlessLapMatrix (R := ℝ) hconn hdiam
  have hxMx_eq : x ⬝ᵥ (M *ᵥ x) =
      (2 * (Fintype.card V : ℝ) - 4) * (x ⬝ᵥ x) - x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) := by
    change x ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ x) = _
    rw [hDQ, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, hJ, smul_zero, add_zero, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hQ_nn : 0 ≤ x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) :=
    G.dotProduct_signlessLapMatrix_mulVec_nonneg x
  have hhi : x ⬝ᵥ (M *ᵥ x) ≤ (2 * (Fintype.card V : ℝ) - 4) * (x ⬝ᵥ x) := by linarith
  exact le_of_mul_le_mul_right (hlo.trans hhi) hx_pos

/-- Unconditional diameter-`≤ 2` spectral gap bound (characteristic root form): for every finite
connected graph `G` with `G.diam ≤ 2`, every root `θ` of `(G.distSignlessLapMatrix ℝ).charpoly`
other than `G.distSignlessLapSpectralRadius` satisfies `θ ≤ 2 * (Fintype.card V : ℝ) - 4`. -/
theorem distSignlessLap_nonMax_eigenvalue_le_two_mul_sub_four_of_diam_le_two
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdiam : G.diam ≤ 2)
    {θ : ℝ} (hθ : θ ∈ (G.distSignlessLapMatrix ℝ).charpoly.roots)
    (hne : θ ≠ G.distSignlessLapSpectralRadius) :
    θ ≤ 2 * (Fintype.card V : ℝ) - 4 := by
  have : Nonempty V := hconn.nonempty
  let hH := G.isHermitian_distSignlessLapMatrix ℝ
  have hmem := hθ
  rw [hH.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map] at hmem
  obtain ⟨k, _, hk⟩ := hmem
  have hk_eq : hH.eigenvalues₀ k = θ := by simpa using hk
  have hk_pos : 0 < k.1 := by
    by_contra hle
    have hk0 : k = ⟨0, Fintype.card_pos⟩ := Fin.ext (Nat.eq_zero_of_not_pos hle)
    subst hk0
    apply hne
    rw [← hk_eq, G.distSignlessLapSpectralRadius_eq_maxEigenvalue,
      (G.isSymm_distSignlessLapMatrix ℝ).maxEigenvalue_eq_eigenvalues₀_zero]
  rw [← hk_eq]
  exact distSignlessLap_eigenvalues₀_le_two_mul_sub_four_of_diam_le_two hconn hdiam hk_pos

/-- Rayleigh lower bound for any nonempty finite graph:
`2 * (minTransmission G : ℝ) ≤ G.distSignlessLapSpectralRadius`. -/
theorem two_mul_minTransmission_le_distSignlessLapSpectralRadius_of_nonempty
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    2 * (minTransmission G : ℝ) ≤ G.distSignlessLapSpectralRadius := by
  classical
  have hone_ne : (1 : V → ℝ) ≠ 0 := fun h0 ↦ by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hval := congrFun h0 v
    simp at hval
  refine G.le_distSignlessLapSpectralRadius_of_dotProduct_mulVec hone_ne ?_
  have hdot1 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by
    simp [dotProduct]
  have hmul : (1 : V → ℝ) ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ (1 : V → ℝ)) =
      ∑ v : V, 2 * (G.transmission v : ℝ) := by
    simp only [dotProduct, Pi.one_apply, one_mul, distSignlessLapMatrix_mulVec_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [transmission_def, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [G.dist_comm]
    ring
  rw [hdot1, hmul]
  calc
    2 * (minTransmission G : ℝ) * (Fintype.card V : ℝ) =
        ∑ _v : V, 2 * (minTransmission G : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v : V, 2 * (G.transmission v : ℝ) :=
      Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (minTransmission_le G v)) zero_le_two

/-- Simplicity of the largest distance signless Laplacian eigenvalue for connected
$\mathcal{C}$-graphs (`2 ≤ m`, `Even m`, `∀ k, 1 ≤ α k`):
`((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots.count ρ_Q = 1`. -/
theorem count_distSignlessLapSpectralRadius_eq_one {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m)
    {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) :
    ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots.count
      (cGraph α).distSignlessLapSpectralRadius = 1 := by
  have hconn := connected_cGraph hm2 hm hα
  have hdiam := diam_le_two_of_connected_isCograph hconn (isCograph_cGraph α)
  have : Nonempty (Σ i : Fin m, Fin (α i)) := hconn.nonempty
  let hH := (cGraph α).isHermitian_distSignlessLapMatrix ℝ
  let k₀ : Fin (Fintype.card (Σ i : Fin m, Fin (α i))) := ⟨0, Fintype.card_pos⟩
  have hρ_eq : hH.eigenvalues₀ k₀ = (cGraph α).distSignlessLapSpectralRadius := by
    rw [(cGraph α).distSignlessLapSpectralRadius_eq_maxEigenvalue,
      ((cGraph α).isSymm_distSignlessLapMatrix ℝ).maxEigenvalue_eq_eigenvalues₀_zero]
  have hroots : ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots =
      Multiset.map hH.eigenvalues₀ Finset.univ.val := by
    simpa [Function.comp_def] using hH.roots_charpoly_eq_eigenvalues₀
  have hperron := two_mul_minTransmission_le_distSignlessLapSpectralRadius hm2 hm hα
  have hgap := two_mul_card_sub_four_lt_two_mul_minTransmission_of_diam_le_two hconn hdiam
  have hnot : (cGraph α).distSignlessLapSpectralRadius ∉
      Multiset.map hH.eigenvalues₀ (Finset.univ.val.erase k₀) := by
    intro hmem
    rw [Multiset.mem_map] at hmem
    obtain ⟨k, hk_er, hk_eq⟩ := hmem
    have hk_ne : k ≠ k₀ := fun h ↦ by
      subst h
      exact (Finset.univ.nodup.notMem_erase) hk_er
    have hk_pos : 0 < k.1 := by
      have hk_val : k.1 ≠ 0 := fun h ↦ hk_ne (Fin.ext h)
      omega
    have hle := distSignlessLap_eigenvalues₀_le_two_mul_sub_four_of_diam_le_two hconn hdiam hk_pos
    linarith
  rw [hroots, ← Multiset.cons_erase (s := Finset.univ.val) (Finset.mem_univ k₀), Multiset.map_cons,
    hρ_eq, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hnot]

/-- **Theorem (`thm:DQgapthm`, strict inequality form)**: for every connected $\mathcal{C}$-graph
`cGraph α` (`2 ≤ m`, `Even m`, `∀ k, 1 ≤ α k`), every characteristic root `θ` other than
`(cGraph α).distSignlessLapSpectralRadius` satisfies
`θ < 2 * (minTransmission (cGraph α) : ℝ)`. -/
theorem distSignlessLap_nonMax_eigenvalue_lt_two_mul_minTransmission {m : ℕ} (hm2 : 2 ≤ m)
    (hm : Even m) {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) {θ : ℝ}
    (hθ : θ ∈ ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots)
    (hne : θ ≠ (cGraph α).distSignlessLapSpectralRadius) :
    θ < 2 * (minTransmission (cGraph α) : ℝ) := by
  have hconn := connected_cGraph hm2 hm hα
  have hdiam := diam_le_two_of_connected_isCograph hconn (isCograph_cGraph α)
  have h1 := distSignlessLap_nonMax_eigenvalue_le_two_mul_sub_four_of_diam_le_two
    hconn hdiam hθ hne
  have h2 := two_mul_card_sub_four_lt_two_mul_minTransmission_of_diam_le_two hconn hdiam
  exact lt_of_le_of_lt h1 h2

/-- **Theorem (`thm:DQgapthm`, non-strict inequality form)**: for every connected
$\mathcal{C}$-graph `cGraph α` (`2 ≤ m`, `Even m`, `∀ k, 1 ≤ α k`), every characteristic root `θ`
other than `(cGraph α).distSignlessLapSpectralRadius` satisfies
`θ ≤ 2 * (minTransmission (cGraph α) : ℝ)`. -/
theorem distSignlessLap_nonMax_eigenvalue_le_two_mul_minTransmission {m : ℕ} (hm2 : 2 ≤ m)
    (hm : Even m) {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) {θ : ℝ}
    (hθ : θ ∈ ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots)
    (hne : θ ≠ (cGraph α).distSignlessLapSpectralRadius) :
    θ ≤ 2 * (minTransmission (cGraph α) : ℝ) :=
  (distSignlessLap_nonMax_eigenvalue_lt_two_mul_minTransmission hm2 hm hα hθ hne).le

/-- **Theorem (`thm:DQgapthm`, eigenvalue-free interval)**: for every connected $\mathcal{C}$-graph
`cGraph α` (`2 ≤ m`, `Even m`, `∀ k, 1 ≤ α k`), the open interval
`Set.Ioo (2 * (minTransmission (cGraph α) : ℝ)) (cGraph α).distSignlessLapSpectralRadius`
contains no characteristic root of `(cGraph α).distSignlessLapMatrix ℝ`. -/
theorem distSignlessLap_eigenvalue_free_Ioo {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m) {α : Fin m → ℕ}
    (hα : ∀ k, 1 ≤ α k) {θ : ℝ}
    (hθ : θ ∈ ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots) :
    θ ∉ Set.Ioo (2 * (minTransmission (cGraph α) : ℝ))
      (cGraph α).distSignlessLapSpectralRadius := by
  rintro ⟨hlo, hhi⟩
  have hlt := distSignlessLap_nonMax_eigenvalue_lt_two_mul_minTransmission hm2 hm hα hθ hhi.ne
  linarith

end EigenvalueFreeGap

/-! ### 5. Worked Example: `C(4, 3, 2, 2)` -/

section ExampleDQGap

private lemma ex_4_3_2_2_hα_gap : ∀ k : Fin 4, 1 ≤ (![4, 3, 2, 2] : Fin 4 → ℕ) k := by
  intro k
  fin_cases k <;> decide

/-- Minimum and maximum transmissions of `C(4, 3, 2, 2)`:
`minTransmission = 11` and `maxTransmission = 17`. -/
theorem ex_4_3_2_2_min_max_transmission :
    minTransmission (cGraph ![4, 3, 2, 2]) = 11 ∧
      (cGraph ![4, 3, 2, 2]).maxTransmission = 17 := by
  have hm2 : 2 ≤ 4 := by decide
  have hm : Even 4 := by decide
  have hα := ex_4_3_2_2_hα_gap
  have hconn := connected_cGraph hm2 hm hα
  have : Nonempty (Σ i : Fin 4, Fin (![4, 3, 2, 2] i)) := hconn.nonempty
  have hbt := ex_4_3_2_2_blockTransmission
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · calc
      minTransmission (cGraph ![4, 3, 2, 2])
          ≤ (cGraph ![4, 3, 2, 2]).transmission ⟨3, ⟨0, hα 3⟩⟩ :=
            minTransmission_le (cGraph ![4, 3, 2, 2]) ⟨3, ⟨0, hα 3⟩⟩
      _ = blockTransmission ![4, 3, 2, 2] 3 := transmission_cGraph hm2 hm hα 3 ⟨0, hα 3⟩
      _ = 11 := by rw [hbt]; decide
  · obtain ⟨⟨i, a⟩, hi⟩ := exists_transmission_eq_minTransmission (cGraph ![4, 3, 2, 2])
    rw [← hi, transmission_cGraph hm2 hm hα i a, hbt]
    fin_cases i <;> decide
  · obtain ⟨⟨i, a⟩, hi⟩ := (cGraph ![4, 3, 2, 2]).exists_transmission_eq_maxTransmission
    rw [← hi, transmission_cGraph hm2 hm hα i a, hbt]
    fin_cases i <;> decide
  · calc
      17 = blockTransmission ![4, 3, 2, 2] 2 := by rw [hbt]; decide
      _ = (cGraph ![4, 3, 2, 2]).transmission ⟨2, ⟨0, hα 2⟩⟩ :=
            (transmission_cGraph hm2 hm hα 2 ⟨0, hα 2⟩).symm
      _ ≤ (cGraph ![4, 3, 2, 2]).maxTransmission :=
            (cGraph ![4, 3, 2, 2]).transmission_le_maxTransmission ⟨2, ⟨0, hα 2⟩⟩

/-- Worked spectral-gap verification for `C(4, 3, 2, 2)` (`ArXiv.tex:490–492`):
`22 ≤ ρ_Q ≤ 34`, `spec(D^Q) ⊆ [0, 34]`, every non-maximal root satisfies `θ ≤ 18 < 22`, and
`(22, ρ_Q)` is eigenvalue-free. -/
theorem ex_4_3_2_2_distSignlessLap_gap :
    (22 : ℝ) ≤ (cGraph ![4, 3, 2, 2]).distSignlessLapSpectralRadius ∧
      (cGraph ![4, 3, 2, 2]).distSignlessLapSpectralRadius ≤ 34 ∧
      (∀ μ ∈ ((cGraph ![4, 3, 2, 2]).distSignlessLapMatrix ℝ).charpoly.roots,
        μ ∈ Set.Icc (0 : ℝ) 34) ∧
      (∀ θ ∈ ((cGraph ![4, 3, 2, 2]).distSignlessLapMatrix ℝ).charpoly.roots,
        θ ≠ (cGraph ![4, 3, 2, 2]).distSignlessLapSpectralRadius → θ ≤ (18 : ℝ) ∧ θ < 22) ∧
      (∀ θ ∈ ((cGraph ![4, 3, 2, 2]).distSignlessLapMatrix ℝ).charpoly.roots,
        θ ∉ Set.Ioo (22 : ℝ) (cGraph ![4, 3, 2, 2]).distSignlessLapSpectralRadius) := by
  have hm2 : 2 ≤ 4 := by decide
  have hm : Even 4 := by decide
  have hα := ex_4_3_2_2_hα_gap
  have hconn := connected_cGraph hm2 hm hα
  have hdiam := diam_le_two_of_connected_isCograph hconn (isCograph_cGraph ![4, 3, 2, 2])
  obtain ⟨hmin, hmax⟩ := ex_4_3_2_2_min_max_transmission
  have hmin_r : (minTransmission (cGraph ![4, 3, 2, 2]) : ℝ) = 11 := by
    rw [hmin]; norm_num
  have hmax_r : ((cGraph ![4, 3, 2, 2]).maxTransmission : ℝ) = 17 := by
    rw [hmax]; norm_num
  have hcard_r : (Fintype.card (Σ i : Fin 4, Fin (![4, 3, 2, 2] i)) : ℝ) = 11 := by
    rw [card_cGraph, Fin.sum_univ_four]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hlo := two_mul_minTransmission_le_distSignlessLapSpectralRadius hm2 hm hα
    rw [hmin_r] at hlo
    linarith
  · have hhi := distSignlessLapSpectralRadius_cGraph_le_two_mul_maxTransmission ![4, 3, 2, 2]
    rw [hmax_r] at hhi
    linarith
  · intro μ hμ
    have hmem := distSignlessLap_eigenvalues_cGraph_mem_Icc ![4, 3, 2, 2] hμ
    rw [hmax_r] at hmem
    exact ⟨hmem.1, by linarith [hmem.2]⟩
  · intro θ hθ hne
    have hle := distSignlessLap_nonMax_eigenvalue_le_two_mul_sub_four_of_diam_le_two
      hconn hdiam hθ hne
    rw [hcard_r] at hle
    exact ⟨by linarith, by linarith⟩
  · intro θ hθ
    have hfree := distSignlessLap_eigenvalue_free_Ioo hm2 hm hα hθ
    rw [hmin_r] at hfree
    rwa [show (2 : ℝ) * 11 = 22 by norm_num] at hfree

end ExampleDQGap

end Papers.arxiv_2610_08599

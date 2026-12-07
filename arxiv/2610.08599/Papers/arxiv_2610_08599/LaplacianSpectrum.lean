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

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Papers.arxiv_2610_08599.DiameterAndMaster

import PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues
import PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds
import PaperLib.Combinatorics.SpectralGraph.LaplacianMoments
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Combinatorial and Distance Laplacian Spectra of $\mathcal{C}$-Graphs

This module formalizes Sections 3.1–3.2 of `arXiv:2610.08599`:

1. **Complete join Laplacian spectrum**: exact root multiset of `(G.join H).lapMatrix ℝ` for
   nonempty finite simple graphs via De Morgan duality `((Gᶜ ⊕g Hᶜ)ᶜ ≃g G.join H)`.
2. **Recursive Laplacian spectrum (`Theorem 3.1`)**: base case `m = 1` and recursive step
   `k → k + 1` for `cGraph α`, together with total multiplicity, bounds `[0, n]`, and simplicity
   of the `0` eigenvalue for `m ≥ 2`.
3. **Closed-form birth-and-propagate spectrum (`Theorem 3.2`) & integrality (`Theorem 3.3`)**:
   explicit `propagatedLapEig` and `propagatedLapEigNat`, exact closed-form multiset identity,
   integrality of `L(cGraph α)` and `D^L(cGraph α)`, and the `C(4, 3, 2, 2)` computation
   (`Example 3.4`).
4. **Maximum eigenvalue & eigenvalue-free intervals (`Theorems 3.5–3.7`)**:
   disconnectedness of `(cGraph α)ᶜ`, exact identity `maxLapEigenvalue (cGraph α) = n`, the
   combinatorial Laplacian enclosure `[α_min, n - α_min]` and forbidden region
   `(0, α_min) ∪ (n - α_min, n)`, the distance-Laplacian enclosure
   `{n} ∪ [n + α_min, 2n - α_min]` and forbidden region
   `(0, n) ∪ (n, n + α_min) ∪ (2n - α_min, 2n)`, and tightness on `C(4, 3, 2, 2)`.

## Main declarations

- `roots_charpoly_lapMatrix_join`
- `roots_charpoly_lapMatrix_cGraph_one`, `roots_charpoly_lapMatrix_cGraph_succ`,
  `card_roots_eq_total_count`, `zero_mem_roots_charpoly_lapMatrix_cGraph`,
  `le_card_of_mem_roots_charpoly_lapMatrix_cGraph`, `count_zero_roots_charpoly_lapMatrix_cGraph`,
  `roots_charpoly_distLapMatrix_of_diam_le_two_eq`, `roots_charpoly_distLapMatrix_cGraph`
- `propagatedLapEig`, `propagatedLapEigNat`, `propagatedLapEig_eq_coe`,
  `roots_charpoly_lapMatrix_cGraph_eq_closedForm`,
  `roots_charpoly_lapMatrix_cGraph_eq_closedForm_nat`
- `roots_charpoly_lapMatrix_cGraph_mem_nat`, `roots_charpoly_distLapMatrix_cGraph_mem_nat`,
  `roots_charpoly_lapMatrix_cGraph_mem_int_nonneg`,
  `roots_charpoly_distLapMatrix_cGraph_mem_int_nonneg`
- `ex_4_3_2_2_lap_roots`, `ex_4_3_2_2_distLap_roots`
- `not_connected_compl_cGraph`, `total_mem_roots_charpoly_lapMatrix_cGraph`,
  `maxLapEigenvalue_cGraph`
- `lapMatrix_eigenvalues_cGraph_mem_Icc`, `lapMatrix_eigenvalues_cGraph_not_mem_Ioo`
- `distLapMatrix_eigenvalues_cGraph_spec`, `ex_4_3_2_2_distLap_gap_tight`

## Source correspondence

- `ArXiv.tex` (`arXiv:2610.08599`):
  - Join Laplacian formula (Section 3.1, line 135): `roots_charpoly_lapMatrix_join`.
  - Theorem 3.1 (`ArXiv.tex:141–146`): `roots_charpoly_lapMatrix_cGraph_one`,
    `roots_charpoly_lapMatrix_cGraph_succ`, `count_zero_roots_charpoly_lapMatrix_cGraph`.
  - Theorem 3.2 (`ArXiv.tex:150–160`): `propagatedLapEig`, `propagatedLapEigNat`,
    `roots_charpoly_lapMatrix_cGraph_eq_closedForm`,
    `roots_charpoly_lapMatrix_cGraph_eq_closedForm_nat`.
  - Theorem 3.3 (`ArXiv.tex:166–168`): `roots_charpoly_lapMatrix_cGraph_mem_nat`,
    `roots_charpoly_distLapMatrix_cGraph_mem_nat`,
    `roots_charpoly_lapMatrix_cGraph_mem_int_nonneg`,
    `roots_charpoly_distLapMatrix_cGraph_mem_int_nonneg`.
  - Example 3.4 (`ArXiv.tex:174–184`): `ex_4_3_2_2_lap_roots`, `ex_4_3_2_2_distLap_roots`.
  - Theorem 3.5 (`ArXiv.tex:190–192`): `not_connected_compl_cGraph`, `maxLapEigenvalue_cGraph`.
  - Theorem 3.6 (`ArXiv.tex:198–200`): `lapMatrix_eigenvalues_cGraph_mem_Icc`,
    `lapMatrix_eigenvalues_cGraph_not_mem_Ioo`.
  - Theorem 3.7 and tightness example (lines 212–230):
    `distLapMatrix_eigenvalues_cGraph_spec`, `ex_4_3_2_2_distLap_gap_tight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08599

open scoped Matrix Polynomial

/-! ### 1. Complete Join Laplacian Spectrum -/

section JoinSpectrum

/-- Root multiset of the combinatorial Laplacian `L(G.join H)` for nonempty finite simple graphs:
`0` and `|V| + |W|`, together with `|W| + μ` for `μ ∈ spec*(L(G))` and `|V| + ν` for
`ν ∈ spec*(L(H))`. -/
theorem roots_charpoly_lapMatrix_join {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.join H).Adj] :
    ((G.join H).lapMatrix ℝ).charpoly.roots =
      0 ::ₘ ((Fintype.card V + Fintype.card W : ℝ) ::ₘ
        (((G.lapMatrix ℝ).charpoly.roots.erase 0).map (fun μ ↦ (Fintype.card W : ℝ) + μ) +
          ((H.lapMatrix ℝ).charpoly.roots.erase 0).map (fun ν ↦ (Fintype.card V : ℝ) + ν))) := by
  classical
  let e : (Gᶜ ⊕g Hᶜ)ᶜ ≃g G.join H :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        rw [SimpleGraph.compl_sum_eq_join_compl, compl_compl, compl_compl]
        simp }
  have hchar : ((G.join H).lapMatrix ℝ).charpoly = ((Gᶜ ⊕g Hᶜ)ᶜ.lapMatrix ℝ).charpoly :=
    (SimpleGraph.Iso.charpoly_lapMatrix_eq e).symm
  rw [hchar, roots_charpoly_lapMatrix_compl (Gᶜ ⊕g Hᶜ), roots_charpoly_lapMatrix_sum Gᶜ Hᶜ,
    roots_charpoly_lapMatrix_compl G, roots_charpoly_lapMatrix_compl H]
  set A := ((G.lapMatrix ℝ).charpoly.roots.erase 0).map (fun μ ↦ (Fintype.card V : ℝ) - μ)
  set B := ((H.lapMatrix ℝ).charpoly.roots.erase 0).map (fun ν ↦ (Fintype.card W : ℝ) - ν)
  have hsum : (0 ::ₘ A) + (0 ::ₘ B) = 0 ::ₘ (0 ::ₘ (A + B)) := by
    rw [Multiset.cons_add, Multiset.add_cons]
  rw [hsum, Multiset.erase_cons_head, Multiset.map_cons, Multiset.map_add, Fintype.card_sum,
    Nat.cast_add, sub_zero]
  congr 2
  congr 1 <;> rw [Multiset.map_map] <;> refine Multiset.map_congr rfl fun x _ ↦ ?_
  · simp only [Function.comp_apply]; ring
  · simp only [Function.comp_apply]; ring

end JoinSpectrum

/-! ### 2. Recursive Laplacian Spectrum (`thm:laprecursion`) and Basic Spectral Bounds -/

section LaplacianRecursion

/-- Base case of `thm:laprecursion`: for `m = 1`, the Laplacian root multiset of `cGraph α` is
`0` with multiplicity `α 0`. -/
theorem roots_charpoly_lapMatrix_cGraph_one (α : Fin 1 → ℕ) :
    ((cGraph α).lapMatrix ℝ).charpoly.roots = Multiset.replicate (α 0) (0 : ℝ) := by
  have hchar : ((cGraph α).lapMatrix ℝ).charpoly =
      ((⊥ : SimpleGraph (Fin (α 0))).lapMatrix ℝ).charpoly :=
    SimpleGraph.Iso.charpoly_lapMatrix_eq (cGraphBotIsoFinOne α)
  rw [hchar, SimpleGraph.lapMatrix_bot, Matrix.charpoly_zero, Fintype.card_fin,
    Polynomial.roots_X_pow, Multiset.nsmul_singleton]

/-- Recursive step of `thm:laprecursion`: for `k ≥ 1` and `∀ i, 1 ≤ α i`, the Laplacian root
multiset of `cGraph α` consists of `0` (multiplicity `1`), the reflected spectrum of
`cGraph (fun i : Fin k ↦ α i.castSucc)` under `θ ↦ n - θ`, and `n_k = ∑ i : Fin k, α i.castSucc`
with multiplicity `α (Fin.last k) - 1`. -/
theorem roots_charpoly_lapMatrix_cGraph_succ {k : ℕ} (hk : 1 ≤ k) {α : Fin (k + 1) → ℕ}
    (hα : ∀ i, 1 ≤ α i) :
    ((cGraph α).lapMatrix ℝ).charpoly.roots =
      0 ::ₘ (((cGraph fun i : Fin k ↦ α i.castSucc).lapMatrix ℝ).charpoly.roots.map
          (fun θ ↦ ((∑ i : Fin (k + 1), α i : ℕ) : ℝ) - θ) +
        Multiset.replicate (α (Fin.last k) - 1) ((∑ i : Fin k, α i.castSucc : ℕ) : ℝ)) := by
  classical
  let α' : Fin k → ℕ := fun i ↦ α i.castSucc
  let G₁ := cGraph α'
  let K := (⊤ : SimpleGraph (Fin (α (Fin.last k))))
  have hne₁ : Nonempty (Σ i : Fin k, Fin (α' i)) :=
    ⟨⟨⟨0, hk⟩, ⟨0, hα _⟩⟩⟩
  have hne₂ : Nonempty (Fin (α (Fin.last k))) :=
    ⟨⟨0, hα (Fin.last k)⟩⟩
  have hchar : ((cGraph α).lapMatrix ℝ).charpoly = ((G₁ ⊕g K)ᶜ.lapMatrix ℝ).charpoly :=
    (SimpleGraph.Iso.charpoly_lapMatrix_eq (cGraphSuccIso α)).symm
  have hcard : (Fintype.card ((Σ i : Fin k, Fin (α' i)) ⊕ Fin (α (Fin.last k))) : ℝ) =
      ((∑ i : Fin (k + 1), α i : ℕ) : ℝ) := by
    rw [Fintype.card_sum, card_cGraph, Fintype.card_fin, ← Fin.sum_univ_castSucc]
  rw [hchar, roots_charpoly_lapMatrix_compl (G₁ ⊕g K), roots_charpoly_lapMatrix_sum G₁ K,
    roots_charpoly_lapMatrix_top (hα (Fin.last k)), hcard]
  have hadd : (G₁.lapMatrix ℝ).charpoly.roots +
      (0 ::ₘ Multiset.replicate (α (Fin.last k) - 1) (α (Fin.last k) : ℝ)) =
      0 ::ₘ ((G₁.lapMatrix ℝ).charpoly.roots +
        Multiset.replicate (α (Fin.last k) - 1) (α (Fin.last k) : ℝ)) :=
    Multiset.add_cons _ _ _
  rw [hadd, Multiset.erase_cons_head, Multiset.map_add, Multiset.map_replicate]
  congr 2
  have hdiff : ((∑ i : Fin (k + 1), α i : ℕ) : ℝ) - (α (Fin.last k) : ℝ) =
      ((∑ i : Fin k, α i.castSucc : ℕ) : ℝ) := by
    rw [Fin.sum_univ_castSucc, Nat.cast_add]
    ring
  rw [hdiff]

/-- Total root count (with algebraic multiplicity) of `((cGraph α).lapMatrix ℝ).charpoly`
equals `∑ i : Fin m, α i`. -/
theorem card_roots_eq_total_count {m : ℕ} (α : Fin m → ℕ) :
    ((cGraph α).lapMatrix ℝ).charpoly.roots.card = ∑ i : Fin m, α i := by
  rw [((cGraph α).isSymm_lapMatrix ℝ).card_roots_charpoly_eq_card, card_cGraph]

/-- For `1 ≤ m` and `∀ i, 1 ≤ α i`, `0` belongs to `((cGraph α).lapMatrix ℝ).charpoly.roots`. -/
theorem zero_mem_roots_charpoly_lapMatrix_cGraph {m : ℕ} (hm : 1 ≤ m) {α : Fin m → ℕ}
    (hα : ∀ i, 1 ≤ α i) :
    (0 : ℝ) ∈ ((cGraph α).lapMatrix ℝ).charpoly.roots := by
  have hne : Nonempty (Σ i : Fin m, Fin (α i)) :=
    ⟨⟨⟨0, hm⟩, ⟨0, hα ⟨0, hm⟩⟩⟩⟩
  rw [← Matrix.mem_spectrum_iff_mem_roots_charpoly]
  exact SimpleGraph.zero_mem_spectrum_lapMatrix ℝ (cGraph α)

/-- Every Laplacian eigenvalue `θ` of `cGraph α` satisfies `0 ≤ θ` and `θ ≤ ∑ i, α i`. -/
theorem le_card_of_mem_roots_charpoly_lapMatrix_cGraph {m : ℕ} (α : Fin m → ℕ) {θ : ℝ}
    (hθ : θ ∈ ((cGraph α).lapMatrix ℝ).charpoly.roots) :
    0 ≤ θ ∧ θ ≤ ((∑ i : Fin m, α i : ℕ) : ℝ) := by
  rw [← Matrix.mem_spectrum_iff_mem_roots_charpoly,
    ((cGraph α).isHermitian_lapMatrix ℝ).spectrum_real_eq_range_eigenvalues] at hθ
  obtain ⟨v, rfl⟩ := hθ
  refine ⟨SimpleGraph.lapMatrix_eigenvalues_nonneg (cGraph α) v, ?_⟩
  let hH := (cGraph α).isHermitian_lapMatrix ℝ
  let u : (Σ i : Fin m, Fin (α i)) → ℝ := ⇑(hH.eigenvectorBasis v)
  have hu_ne : u ≠ 0 := fun h0 ↦
    hH.eigenvectorBasis.orthonormal.ne_zero v (PiLp.ext fun w ↦ congrFun h0 w)
  have hle := SimpleGraph.le_card_of_lapMatrix_eigenvector (cGraph α) hu_ne
    (hH.mulVec_eigenvectorBasis v)
  rwa [card_cGraph] at hle

/-- For `2 ≤ m` and `∀ i, 1 ≤ α i`, `0` has multiplicity `1` in
`((cGraph α).lapMatrix ℝ).charpoly.roots`. -/
theorem count_zero_roots_charpoly_lapMatrix_cGraph {m : ℕ} (hm : 2 ≤ m) {α : Fin m → ℕ}
    (hα : ∀ i, 1 ≤ α i) :
    Multiset.count (0 : ℝ) ((cGraph α).lapMatrix ℝ).charpoly.roots = 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  rw [roots_charpoly_lapMatrix_cGraph_succ hk hα, Multiset.count_cons_self,
    Multiset.count_add]
  have h1 : Multiset.count (0 : ℝ)
      (((cGraph fun i : Fin k ↦ α i.castSucc).lapMatrix ℝ).charpoly.roots.map
        (fun θ ↦ ((∑ i : Fin (k + 1), α i : ℕ) : ℝ) - θ)) = 0 := by
    rw [Multiset.count_eq_zero]
    intro hmem
    rw [Multiset.mem_map] at hmem
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := hmem
    have hθ_le := (le_card_of_mem_roots_charpoly_lapMatrix_cGraph
      (fun i : Fin k ↦ α i.castSucc) hθ_mem).2
    have hN : (∑ i : Fin k, α i.castSucc) < ∑ i : Fin (k + 1), α i := by
      rw [Fin.sum_univ_castSucc]
      have hlast : 1 ≤ α (Fin.last k) := hα (Fin.last k)
      omega
    have hN_real : ((∑ i : Fin k, α i.castSucc : ℕ) : ℝ) <
        ((∑ i : Fin (k + 1), α i : ℕ) : ℝ) := Nat.cast_lt.mpr hN
    linarith
  have h2 : Multiset.count (0 : ℝ)
      (Multiset.replicate (α (Fin.last k) - 1) ((∑ i : Fin k, α i.castSucc : ℕ) : ℝ)) = 0 := by
    rw [Multiset.count_eq_zero]
    intro hmem
    have heq := Multiset.eq_of_mem_replicate hmem
    have hpos : 0 < ∑ i : Fin k, α i.castSucc := by
      calc 0 < α (⟨0, hk⟩ : Fin k).castSucc := hα _
        _ ≤ ∑ i : Fin k, α i.castSucc :=
          Finset.single_le_sum (f := fun i : Fin k ↦ α i.castSucc)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hk⟩ : Fin k))
    have hpos_real : (0 : ℝ) < ((∑ i : Fin k, α i.castSucc : ℕ) : ℝ) :=
      Nat.cast_pos.mpr hpos
    linarith
  rw [h1, h2]

/-- Direct multiset version of `lem:master`: for a connected finite simple graph `G` with
`G.diam ≤ 2`, `(G.distLapMatrix ℝ).charpoly.roots` is `0 ::ₘ (L.roots.erase 0).map (2|V| - ·)`.
-/
theorem roots_charpoly_distLapMatrix_of_diam_le_two_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hdiam : G.diam ≤ 2) :
    (G.distLapMatrix ℝ).charpoly.roots =
      0 ::ₘ ((G.lapMatrix ℝ).charpoly.roots.erase 0).map
        (fun μ ↦ 2 * (Fintype.card V : ℝ) - μ) := by
  obtain ⟨R, hL, hDL⟩ := roots_charpoly_distLapMatrix_of_diam_le_two hconn hdiam
  have hR : (G.lapMatrix ℝ).charpoly.roots.erase 0 = R := by
    rw [hL, Multiset.erase_cons_head]
  rwa [hR]

/-- Distance-Laplacian root multiset of a connected $\mathcal{C}$-graph `cGraph α` (`2 ≤ m`,
`Even m`, `∀ i, 1 ≤ α i`) expressed by reflecting the combinatorial Laplacian spectrum through `2n`.
-/
theorem roots_charpoly_distLapMatrix_cGraph {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    ((cGraph α).distLapMatrix ℝ).charpoly.roots =
      0 ::ₘ (((cGraph α).lapMatrix ℝ).charpoly.roots.erase 0).map
        (fun μ ↦ 2 * ((∑ i : Fin m, α i : ℕ) : ℝ) - μ) := by
  have hconn := connected_cGraph hm hm_even hα
  have hdiam := diam_le_two_of_connected_isCograph hconn (isCograph_cGraph α)
  rw [roots_charpoly_distLapMatrix_of_diam_le_two_eq hconn hdiam, card_cGraph]

end LaplacianRecursion

/-! ### 3. Closed Form (`thm:closedform`), Integrality (`thm:integral`), and `C(4, 3, 2, 2)` -/

section ClosedFormAndIntegrality

/-- Propagated Laplacian eigenvalue `λ(b, v)` (`b = i.1 + 1`) born at step `i : Fin m` with
birth value `v : ℝ` (`thm:closedform`). -/
@[expose] def propagatedLapEig {m : ℕ} (α : Fin m → ℕ) (i : Fin m) (v : ℝ) : ℝ :=
  let tail : ℝ := ∑ j : Fin m, if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then (α j : ℝ) else 0
  if Even (m - (i.1 + 1)) then v + tail
  else ((∑ j : Fin m, α j : ℕ) : ℝ) - v - tail

/-- Definitional unfolding of `propagatedLapEig`. -/
theorem propagatedLapEig_def {m : ℕ} (α : Fin m → ℕ) (i : Fin m) (v : ℝ) :
    propagatedLapEig α i v =
      let tail : ℝ := ∑ j : Fin m, if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then (α j : ℝ) else 0
      if Even (m - (i.1 + 1)) then v + tail
      else ((∑ j : Fin m, α j : ℕ) : ℝ) - v - tail :=
  rfl

/-- Natural-number propagated Laplacian eigenvalue `λ(b, v)` (`b = i.1 + 1`) for integral birth
values `v : ℕ`. -/
@[expose] def propagatedLapEigNat {m : ℕ} (α : Fin m → ℕ) (i : Fin m) (v : ℕ) : ℕ :=
  let tail : ℕ := ∑ j : Fin m, if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then α j else 0
  if Even (m - (i.1 + 1)) then v + tail
  else (∑ j : Fin m, α j) - (v + tail)

/-- Definitional unfolding of `propagatedLapEigNat`. -/
theorem propagatedLapEigNat_def {m : ℕ} (α : Fin m → ℕ) (i : Fin m) (v : ℕ) :
    propagatedLapEigNat α i v =
      let tail : ℕ := ∑ j : Fin m, if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then α j else 0
      if Even (m - (i.1 + 1)) then v + tail
      else (∑ j : Fin m, α j) - (v + tail) :=
  rfl

private lemma partialSum_add_tail_le {m : ℕ} (α : Fin m → ℕ) (i : Fin m) :
    partialSum α i.1 +
        (∑ j : Fin m, if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then α j else 0) ≤
      ∑ j : Fin m, α j := by
  rw [partialSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs <;> omega

/-- Compatibility between `propagatedLapEig` and `propagatedLapEigNat` whenever
`v ≤ partialSum α i.1`. -/
theorem propagatedLapEig_eq_coe {m : ℕ} (α : Fin m → ℕ) (i : Fin m) {v : ℕ}
    (hv : v ≤ partialSum α i.1) :
    propagatedLapEig α i (v : ℝ) = (propagatedLapEigNat α i v : ℝ) := by
  rw [propagatedLapEig_def, propagatedLapEigNat_def]
  have hle : v + ∑ j : Fin m, (if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then α j else 0) ≤
      ∑ j : Fin m, α j :=
    (Nat.add_le_add_right hv _).trans (partialSum_add_tail_le α i)
  have hcast_tail :
      ((∑ j : Fin m, if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then α j else 0 : ℕ) : ℝ) =
        ∑ j : Fin m, if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then (α j : ℝ) else 0 := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  by_cases hev : Even (m - (i.1 + 1))
  · simp only [hev, ↓reduceIte, Nat.cast_add, hcast_tail]
  · simp only [hev, ↓reduceIte, Nat.cast_sub hle, Nat.cast_add, hcast_tail]
    ring

private lemma multiset_map_finset_sum {ι A B : Type*} (s : Finset ι) (f : A → B)
    (g : ι → Multiset A) :
    (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Multiset.map_add, ih, Finset.sum_insert hi]

private lemma propagatedLapEig_last {k : ℕ} (α : Fin (k + 1) → ℕ) (v : ℝ) :
    propagatedLapEig α (Fin.last k) v = v := by
  rw [propagatedLapEig_def]
  have hev : Even (k + 1 - ((Fin.last k).1 + 1)) := by simp
  have htail :
      ∑ j : Fin (k + 1),
        (if (Fin.last k).1 < j.1 ∧ j.1 % 2 = (Fin.last k).1 % 2 then (α j : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hnot : ¬ ((Fin.last k).1 < j.1 ∧ j.1 % 2 = (Fin.last k).1 % 2) := by
        simp only [Fin.val_last]
        omega
      simp only [hnot, ↓reduceIte]
  simp only [hev, ↓reduceIte, htail, add_zero]

private lemma propagatedLapEig_succ_castSucc {k : ℕ} (α : Fin (k + 1) → ℕ) (i : Fin k) (v : ℝ) :
    propagatedLapEig α i.castSucc v =
      ((∑ j : Fin (k + 1), α j : ℕ) : ℝ) -
        propagatedLapEig (fun j : Fin k ↦ α j.castSucc) i v := by
  rw [propagatedLapEig_def, propagatedLapEig_def]
  let T : ℝ := ∑ j : Fin k, if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then (α j.castSucc : ℝ) else 0
  have hsum : ((∑ j : Fin (k + 1), α j : ℕ) : ℝ) =
      ((∑ j : Fin k, α j.castSucc : ℕ) : ℝ) + (α (Fin.last k) : ℝ) := by
    rw [Fin.sum_univ_castSucc, Nat.cast_add]
  have htail :
      (∑ j : Fin (k + 1),
        if i.castSucc.1 < j.1 ∧ j.1 % 2 = i.castSucc.1 % 2 then (α j : ℝ) else 0) =
        T + if i.1 < k ∧ k % 2 = i.1 % 2 then (α (Fin.last k) : ℝ) else 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [T]
  have hparity : Even (k + 1 - (i.castSucc.1 + 1)) ↔ ¬ Even (k - (i.1 + 1)) := by
    have hi : i.1 < k := i.isLt
    rw [Fin.val_castSucc, show k + 1 - (i.1 + 1) = (k - (i.1 + 1)) + 1 by omega,
      Nat.even_add_one]
  have hmod : Even (k - (i.1 + 1)) ↔ k % 2 ≠ i.1 % 2 := by
    have hi : i.1 < k := i.isLt
    rw [Nat.even_iff]
    omega
  rw [htail]
  by_cases hev : Even (k - (i.1 + 1))
  · have hev' : ¬ Even (k + 1 - (i.castSucc.1 + 1)) := fun h ↦ (hparity.mp h) hev
    have hneq : k % 2 ≠ i.1 % 2 := hmod.mp hev
    simp only [hev, hev', ↓reduceIte, hneq, and_false, add_zero]
    ring
  · have hev' : Even (k + 1 - (i.castSucc.1 + 1)) := hparity.mpr hev
    have heq : k % 2 = i.1 % 2 := by_contra fun hne ↦ hev (hmod.mpr hne)
    simp only [hev, hev', ↓reduceIte, i.isLt, heq, and_self, hsum]
    ring

private lemma partialSum_castSucc {k : ℕ} (α : Fin (k + 1) → ℕ) (i : Fin k) :
    partialSum α i.1 = partialSum (fun j : Fin k ↦ α j.castSucc) i.1 := by
  rw [partialSum_def, partialSum_def, Fin.sum_univ_castSucc]
  simp [Nat.not_lt.mpr i.isLt.le]

private lemma partialSum_last_val {k : ℕ} (α : Fin (k + 1) → ℕ) :
    partialSum α k = ∑ j : Fin k, α j.castSucc := by
  rw [partialSum_def, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, lt_irrefl, ↓reduceIte, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]

/-- **Theorem (`thm:closedform`)**: For `1 ≤ m` and `∀ i, 1 ≤ α i`, the Laplacian root multiset of
`cGraph α` equals the sum over birth steps `i : Fin m` of the propagated multisets of `0`
(multiplicity `α i` at `i = 0`, multiplicity `1` at `i > 0`) and `partialSum α i.1`
(multiplicity `α i - 1` at `i > 0`). -/
theorem roots_charpoly_lapMatrix_cGraph_eq_closedForm {m : ℕ} (hm : 1 ≤ m) {α : Fin m → ℕ}
    (hα : ∀ i, 1 ≤ α i) :
    ((cGraph α).lapMatrix ℝ).charpoly.roots =
      ∑ i : Fin m,
        (if i.1 = 0 then Multiset.replicate (α i) (propagatedLapEig α i 0)
         else propagatedLapEig α i 0 ::ₘ
           Multiset.replicate (α i - 1) (propagatedLapEig α i (partialSum α i.1))) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      rw [roots_charpoly_lapMatrix_cGraph_one α, Fin.sum_univ_one]
      have hprop : propagatedLapEig α 0 0 = 0 := by
        simpa [Fin.last] using propagatedLapEig_last α 0
      simp [hprop]
    · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let α' : Fin k → ℕ := fun i ↦ α i.castSucc
      have hα' : ∀ i : Fin k, 1 ≤ α' i := fun i ↦ hα i.castSucc
      rw [roots_charpoly_lapMatrix_cGraph_succ hk hα, ih hk hα', multiset_map_finset_sum]
      have hcast_terms :
          (∑ i : Fin k,
            (if i.1 = 0 then Multiset.replicate (α' i) (propagatedLapEig α' i 0)
             else propagatedLapEig α' i 0 ::ₘ
               Multiset.replicate (α' i - 1) (propagatedLapEig α' i (partialSum α' i.1))).map
              (fun θ ↦ ((∑ j : Fin (k + 1), α j : ℕ) : ℝ) - θ)) =
            ∑ i : Fin k,
              (if i.castSucc.1 = 0 then
                Multiset.replicate (α i.castSucc) (propagatedLapEig α i.castSucc 0)
               else propagatedLapEig α i.castSucc 0 ::ₘ
                 Multiset.replicate (α i.castSucc - 1)
                   (propagatedLapEig α i.castSucc (partialSum α i.castSucc.1))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi0 : i.1 = 0
        · simp [hi0, α', Multiset.map_replicate, propagatedLapEig_succ_castSucc]
        · simp [hi0, α', Multiset.map_cons, Multiset.map_replicate,
            propagatedLapEig_succ_castSucc, partialSum_castSucc]
      have hlast_term :
          (if (Fin.last k).1 = 0 then
            Multiset.replicate (α (Fin.last k)) (propagatedLapEig α (Fin.last k) 0)
           else propagatedLapEig α (Fin.last k) 0 ::ₘ
             Multiset.replicate (α (Fin.last k) - 1)
               (propagatedLapEig α (Fin.last k) (partialSum α (Fin.last k).1))) =
            0 ::ₘ Multiset.replicate (α (Fin.last k) - 1)
              ((∑ j : Fin k, α j.castSucc : ℕ) : ℝ) := by
        simp [hk0, propagatedLapEig_last, partialSum_last_val]
      rw [hcast_terms]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      rw [hlast_term, ← Multiset.add_cons]

/-- Natural-number multiset form of `thm:closedform`: for `1 ≤ m` and `∀ i, 1 ≤ α i`,
`((cGraph α).lapMatrix ℝ).charpoly.roots` is the image under `(Nat.cast : ℕ → ℝ)` of the
`ℕ`-valued birth-and-propagate multiset. -/
theorem roots_charpoly_lapMatrix_cGraph_eq_closedForm_nat {m : ℕ} (hm : 1 ≤ m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    ((cGraph α).lapMatrix ℝ).charpoly.roots =
      (∑ i : Fin m,
        (if i.1 = 0 then Multiset.replicate (α i) (propagatedLapEigNat α i 0)
         else propagatedLapEigNat α i 0 ::ₘ
           Multiset.replicate (α i - 1)
             (propagatedLapEigNat α i (partialSum α i.1)))).map (Nat.cast : ℕ → ℝ) := by
  rw [roots_charpoly_lapMatrix_cGraph_eq_closedForm hm hα, multiset_map_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprop0 : propagatedLapEig α i 0 = (propagatedLapEigNat α i 0 : ℝ) := by
    simpa using propagatedLapEig_eq_coe α i (Nat.zero_le _)
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte, Multiset.map_replicate]
    rw [hprop0]
  · simp only [hi0, ↓reduceIte, Multiset.map_cons, Multiset.map_replicate]
    rw [hprop0, propagatedLapEig_eq_coe α i le_rfl]

/-- **Theorem (`thm:integral`, Laplacian part)**: every Laplacian eigenvalue of `cGraph α`
(`1 ≤ m`, `∀ i, 1 ≤ α i`) is a natural number. -/
theorem roots_charpoly_lapMatrix_cGraph_mem_nat {m : ℕ} (hm : 1 ≤ m) {α : Fin m → ℕ}
    (hα : ∀ i, 1 ≤ α i) {μ : ℝ} (hμ : μ ∈ ((cGraph α).lapMatrix ℝ).charpoly.roots) :
    ∃ k : ℕ, μ = (k : ℝ) := by
  rw [roots_charpoly_lapMatrix_cGraph_eq_closedForm_nat hm hα, Multiset.mem_map] at hμ
  obtain ⟨k, _, rfl⟩ := hμ
  exact ⟨k, rfl⟩

/-- Nonnegative-integer form of `thm:integral` for `L(cGraph α)`. -/
theorem roots_charpoly_lapMatrix_cGraph_mem_int_nonneg {m : ℕ} (hm : 1 ≤ m) {α : Fin m → ℕ}
    (hα : ∀ i, 1 ≤ α i) {μ : ℝ} (hμ : μ ∈ ((cGraph α).lapMatrix ℝ).charpoly.roots) :
    ∃ z : ℤ, 0 ≤ z ∧ μ = (z : ℝ) := by
  obtain ⟨k, rfl⟩ := roots_charpoly_lapMatrix_cGraph_mem_nat hm hα hμ
  exact ⟨(k : ℤ), Int.natCast_nonneg k, by simp⟩

/-- **Theorem (`thm:integral`, distance-Laplacian part)**: every distance-Laplacian eigenvalue of
a connected $\mathcal{C}$-graph `cGraph α` (`2 ≤ m`, `Even m`, `∀ i, 1 ≤ α i`) is a natural
number. -/
theorem roots_charpoly_distLapMatrix_cGraph_mem_nat {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) {θ : ℝ}
    (hθ : θ ∈ ((cGraph α).distLapMatrix ℝ).charpoly.roots) :
    ∃ k : ℕ, θ = (k : ℝ) := by
  rw [roots_charpoly_distLapMatrix_cGraph hm hm_even hα, Multiset.mem_cons] at hθ
  rcases hθ with rfl | hmem
  · exact ⟨0, Nat.cast_zero.symm⟩
  · rw [Multiset.mem_map] at hmem
    obtain ⟨μ, hμ_erase, rfl⟩ := hmem
    have hμ : μ ∈ ((cGraph α).lapMatrix ℝ).charpoly.roots := Multiset.mem_of_mem_erase hμ_erase
    obtain ⟨k, rfl⟩ := roots_charpoly_lapMatrix_cGraph_mem_nat (by omega) hα hμ
    have hk_le : k ≤ ∑ i : Fin m, α i := by
      exact_mod_cast (le_card_of_mem_roots_charpoly_lapMatrix_cGraph α hμ).2
    refine ⟨2 * (∑ i : Fin m, α i) - k, ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]

/-- Nonnegative-integer form of `thm:integral` for `D^L(cGraph α)`. -/
theorem roots_charpoly_distLapMatrix_cGraph_mem_int_nonneg {m : ℕ} (hm : 2 ≤ m)
    (hm_even : Even m) {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) {θ : ℝ}
    (hθ : θ ∈ ((cGraph α).distLapMatrix ℝ).charpoly.roots) :
    ∃ z : ℤ, 0 ≤ z ∧ θ = (z : ℝ) := by
  obtain ⟨k, rfl⟩ := roots_charpoly_distLapMatrix_cGraph_mem_nat hm hm_even hα hθ
  exact ⟨(k : ℤ), Int.natCast_nonneg k, by simp⟩

private lemma ex_4_3_2_2_hα : ∀ i : Fin 4, 1 ≤ (![4, 3, 2, 2] : Fin 4 → ℕ) i := by
  intro i
  fin_cases i <;> decide

private lemma ex_4_3_2_2_nat_lap_multiset :
    (∑ i : Fin 4,
      (if i.1 = 0 then Multiset.replicate (![4, 3, 2, 2] i)
          (propagatedLapEigNat ![4, 3, 2, 2] i 0)
       else propagatedLapEigNat ![4, 3, 2, 2] i 0 ::ₘ
         Multiset.replicate (![4, 3, 2, 2] i - 1)
           (propagatedLapEigNat ![4, 3, 2, 2] i (partialSum ![4, 3, 2, 2] i.1)))) =
      ({0, 2, 4, 6, 6, 9, 9, 9, 9, 9, 11} : Multiset ℕ) := by
  let α : Fin 4 → ℕ := ![4, 3, 2, 2]
  have hps1 : partialSum α 1 = 4 := by
    rw [partialSum_succ_of_lt α (by decide), partialSum_zero, zero_add]; decide
  have hps2 : partialSum α 2 = 7 := by
    rw [partialSum_succ_of_lt α (by decide), hps1]; decide
  have hps3 : partialSum α 3 = 9 := by
    rw [partialSum_succ_of_lt α (by decide), hps2]; decide
  have hp0 : propagatedLapEigNat α 0 0 = 9 := by
    rw [propagatedLapEigNat_def]; dsimp [α]; simp_rw [Fin.sum_univ_four]; decide
  have hp10 : propagatedLapEigNat α 1 0 = 2 := by
    rw [propagatedLapEigNat_def]; simp [α, Fin.sum_univ_four]
  have hp11 : propagatedLapEigNat α 1 (partialSum α 1) = 6 := by
    rw [hps1, propagatedLapEigNat_def]; simp [α, Fin.sum_univ_four]
  have hp20 : propagatedLapEigNat α 2 0 = 11 := by
    rw [propagatedLapEigNat_def]; simp [α, Fin.sum_univ_four]
  have hp21 : propagatedLapEigNat α 2 (partialSum α 2) = 4 := by
    rw [hps2, propagatedLapEigNat_def]; simp [α, Fin.sum_univ_four]
  have hp30 : propagatedLapEigNat α 3 0 = 0 := by
    rw [propagatedLapEigNat_def]; simp [α, Fin.sum_univ_four]
  have hp31 : propagatedLapEigNat α 3 (partialSum α 3) = 9 := by
    rw [hps3, propagatedLapEigNat_def]; simp [α, Fin.sum_univ_four]
  rw [Fin.sum_univ_four]
  change (if (0 : Fin 4).1 = 0 then Multiset.replicate (α 0) (propagatedLapEigNat α 0 0)
      else propagatedLapEigNat α 0 0 ::ₘ
        Multiset.replicate (α 0 - 1) (propagatedLapEigNat α 0 (partialSum α 0))) +
    (if (1 : Fin 4).1 = 0 then Multiset.replicate (α 1) (propagatedLapEigNat α 1 0)
      else propagatedLapEigNat α 1 0 ::ₘ
        Multiset.replicate (α 1 - 1) (propagatedLapEigNat α 1 (partialSum α 1))) +
    (if (2 : Fin 4).1 = 0 then Multiset.replicate (α 2) (propagatedLapEigNat α 2 0)
      else propagatedLapEigNat α 2 0 ::ₘ
        Multiset.replicate (α 2 - 1) (propagatedLapEigNat α 2 (partialSum α 2))) +
    (if (3 : Fin 4).1 = 0 then Multiset.replicate (α 3) (propagatedLapEigNat α 3 0)
      else propagatedLapEigNat α 3 0 ::ₘ
        Multiset.replicate (α 3 - 1) (propagatedLapEigNat α 3 (partialSum α 3))) = _
  rw [hp0, hp10, hp11, hp20, hp21, hp30, hp31]
  decide

/-- **Example (`ex:main`, Laplacian part)**: for `C(4, 3, 2, 2)`, the combinatorial Laplacian
spectrum is `{0, 2, 4, 6, 6, 9, 9, 9, 9, 9, 11}`. -/
theorem ex_4_3_2_2_lap_roots :
    ((cGraph ![4, 3, 2, 2]).lapMatrix ℝ).charpoly.roots =
      ({0, 2, 4, 6, 6, 9, 9, 9, 9, 9, 11} : Multiset ℝ) := by
  rw [roots_charpoly_lapMatrix_cGraph_eq_closedForm_nat (by decide) ex_4_3_2_2_hα,
    ex_4_3_2_2_nat_lap_multiset]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Nat.cast_zero, Nat.cast_ofNat]

/-- **Example (`ex:main`, distance-Laplacian part)**: for `C(4, 3, 2, 2)`, the distance-Laplacian
spectrum is `{0, 11, 13, 13, 13, 13, 13, 16, 16, 18, 20}`. -/
theorem ex_4_3_2_2_distLap_roots :
    ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.roots =
      ({0, 11, 13, 13, 13, 13, 13, 16, 16, 18, 20} : Multiset ℝ) := by
  have hsum : ((∑ i : Fin 4, ![4, 3, 2, 2] i : ℕ) : ℝ) = 11 := by
    simp [Fin.sum_univ_four]
  rw [roots_charpoly_distLapMatrix_cGraph (by decide) (by decide) ex_4_3_2_2_hα,
    ex_4_3_2_2_lap_roots, hsum]
  have hcons :
      ({0, 2, 4, 6, 6, 9, 9, 9, 9, 9, 11} : Multiset ℝ) =
        (0 : ℝ) ::ₘ ({2, 4, 6, 6, 9, 9, 9, 9, 9, 11} : Multiset ℕ).map (Nat.cast : ℕ → ℝ) := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Nat.cast_ofNat]
  rw [hcons, Multiset.erase_cons_head, Multiset.map_map]
  have hmap :
      ({2, 4, 6, 6, 9, 9, 9, 9, 9, 11} : Multiset ℕ).map
          ((fun μ : ℝ ↦ 2 * 11 - μ) ∘ (Nat.cast : ℕ → ℝ)) =
        (({2, 4, 6, 6, 9, 9, 9, 9, 9, 11} : Multiset ℕ).map
          (fun μ ↦ 22 - μ)).map (Nat.cast : ℕ → ℝ) := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Function.comp_apply]
    norm_num
  have hnat :
      0 ::ₘ (({2, 4, 6, 6, 9, 9, 9, 9, 9, 11} : Multiset ℕ).map (fun μ ↦ 22 - μ)) =
        ({0, 11, 13, 13, 13, 13, 13, 16, 16, 18, 20} : Multiset ℕ) := by
    decide
  rw [hmap, ← Nat.cast_zero (R := ℝ), ← Multiset.map_cons (f := (Nat.cast : ℕ → ℝ)) 0 _, hnat]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Nat.cast_zero,
    Nat.cast_ofNat]

end ClosedFormAndIntegrality

/-! ### 4. Maximum Eigenvalue and Eigenvalue-Free Regions (`thm:maxeig`, `thm:Lgap`, `thm:main`) -/

section EigenvalueFreeIntervals

/-- For `2 ≤ m` and `∀ i, 1 ≤ α i`, the complement `(cGraph α)ᶜ` is disconnected. -/
theorem not_connected_compl_cGraph {m : ℕ} (hm : 2 ≤ m) {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    ¬ (cGraph α)ᶜ.Connected := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  let G₁ := cGraph (fun i : Fin k ↦ α i.castSucc)
  let K := (⊤ : SimpleGraph (Fin (α (Fin.last k))))
  have hiso : G₁ ⊕g K ≃g (cGraph α)ᶜ := by
    have h1 : (G₁ ⊕g K)ᶜᶜ = G₁ ⊕g K := compl_compl (G₁ ⊕g K)
    exact h1 ▸ (cGraphSuccIso α).compl
  intro hconn
  have hreach : (G₁ ⊕g K).Reachable (.inl ⟨⟨0, hk⟩, ⟨0, hα _⟩⟩) (.inr ⟨0, hα (Fin.last k)⟩) := by
    obtain ⟨w⟩ := hconn (hiso (.inl ⟨⟨0, hk⟩, ⟨0, hα _⟩⟩)) (hiso (.inr ⟨0, hα (Fin.last k)⟩))
    exact ⟨(w.map hiso.symm.toHom).copy (hiso.symm_apply_apply _) (hiso.symm_apply_apply _)⟩
  obtain ⟨w⟩ := hreach
  have hstay : ∀ {x y : (Σ i : Fin k, Fin (α i.castSucc)) ⊕ Fin (α (Fin.last k))},
      (G₁ ⊕g K).Walk x y → (∃ u, x = .inl u) → ∃ v, y = .inl v := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons x z y hadj _ ih =>
      rintro ⟨u, rfl⟩
      rcases z with v | w'
      · exact ih ⟨v, rfl⟩
      · exact False.elim ((SimpleGraph.not_adj_sum_inl_inr u w') hadj)
  obtain ⟨v, hv⟩ := hstay w ⟨_, rfl⟩
  cases hv

/-- For `2 ≤ m` and `∀ i, 1 ≤ α i`, `n = ∑ i, α i` belongs to
`((cGraph α).lapMatrix ℝ).charpoly.roots`. -/
theorem total_mem_roots_charpoly_lapMatrix_cGraph {m : ℕ} (hm : 2 ≤ m) {α : Fin m → ℕ}
    (hα : ∀ i, 1 ≤ α i) :
    ((∑ i : Fin m, α i : ℕ) : ℝ) ∈ ((cGraph α).lapMatrix ℝ).charpoly.roots := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  rw [roots_charpoly_lapMatrix_cGraph_succ hk hα, Multiset.mem_cons]
  right
  refine Multiset.mem_add.mpr (Or.inl ?_)
  rw [Multiset.mem_map]
  refine ⟨0, zero_mem_roots_charpoly_lapMatrix_cGraph hk (fun i ↦ hα i.castSucc), by ring⟩

/-- **Theorem (`thm:maxeig`)**: For every $\mathcal{C}$-graph `cGraph α` with `2 ≤ m` and
`∀ i, 1 ≤ α i`, the maximum Laplacian eigenvalue equals `n = ∑ i, α i` exactly. -/
theorem maxLapEigenvalue_cGraph {m : ℕ} (hm : 2 ≤ m) {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    (cGraph α).maxLapEigenvalue = ((∑ i : Fin m, α i : ℕ) : ℝ) := by
  have hle : (cGraph α).maxLapEigenvalue ≤ ((∑ i : Fin m, α i : ℕ) : ℝ) := by
    simpa [card_cGraph] using SimpleGraph.maxLapEigenvalue_le_card (cGraph α)
  have hmem := total_mem_roots_charpoly_lapMatrix_cGraph hm hα
  rw [← Matrix.mem_spectrum_iff_mem_roots_charpoly,
    ((cGraph α).isHermitian_lapMatrix ℝ).spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨v, hv⟩ := hmem
  let hH := (cGraph α).isHermitian_lapMatrix ℝ
  let u : (Σ i : Fin m, Fin (α i)) → ℝ := ⇑(hH.eigenvectorBasis v)
  have hu_ne : u ≠ 0 := fun h0 ↦
    hH.eigenvectorBasis.orthonormal.ne_zero v (PiLp.ext fun w ↦ congrFun h0 w)
  have heig : (cGraph α).lapMatrix ℝ *ᵥ u = ((∑ i : Fin m, α i : ℕ) : ℝ) • u := by
    rw [← hv]
    exact hH.mulVec_eigenvectorBasis v
  have hge := SimpleGraph.le_maxLapEigenvalue_of_eigenvector (cGraph α) hu_ne heig
  exact le_antisymm hle hge

private lemma minBlockSize_le_castSucc {k : ℕ} (hk : 1 ≤ k) (α : Fin (k + 1) → ℕ) :
    minBlockSize α ≤ minBlockSize (fun i : Fin k ↦ α i.castSucc) := by
  obtain ⟨i, hi⟩ := exists_eq_minBlockSize hk (fun i : Fin k ↦ α i.castSucc)
  rw [← hi]
  exact minBlockSize_le α i.castSucc

private lemma two_mul_minBlockSize_le_sum {m : ℕ} (hm : 2 ≤ m) (α : Fin m → ℕ) :
    2 * minBlockSize α ≤ ∑ i : Fin m, α i := by
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hsum2 : α ⟨0, by omega⟩ + α ⟨1, by omega⟩ ≤ ∑ i : Fin m, α i := by
    calc α ⟨0, by omega⟩ + α ⟨1, by omega⟩
        = ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)), α i := by
          rw [Finset.sum_pair h01]
      _ ≤ ∑ i : Fin m, α i := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have h0m := minBlockSize_le α ⟨0, by omega⟩
  have h1m := minBlockSize_le α ⟨1, by omega⟩
  omega

/-- **Theorem (`thm:Lgap`)**: For every $\mathcal{C}$-graph `cGraph α` (`2 ≤ m`,
`∀ i, 1 ≤ α i`), every Laplacian eigenvalue `μ` other than `0` and `n = ∑ i, α i` lies in
`[α_min, n - α_min]`. -/
theorem lapMatrix_eigenvalues_cGraph_mem_Icc {m : ℕ} (hm : 2 ≤ m) {α : Fin m → ℕ}
    (hα : ∀ i, 1 ≤ α i) {μ : ℝ} (hμ : μ ∈ ((cGraph α).lapMatrix ℝ).charpoly.roots)
    (hμ0 : μ ≠ 0) (hμn : μ ≠ ((∑ i : Fin m, α i : ℕ) : ℝ)) :
    (minBlockSize α : ℝ) ≤ μ ∧ μ ≤ ((∑ i : Fin m, α i : ℕ) : ℝ) - (minBlockSize α : ℝ) := by
  induction m generalizing μ with
  | zero => omega
  | succ k ih =>
    have hk : 1 ≤ k := by omega
    let α' : Fin k → ℕ := fun i ↦ α i.castSucc
    have hα' : ∀ i : Fin k, 1 ≤ α' i := fun i ↦ hα i.castSucc
    rw [roots_charpoly_lapMatrix_cGraph_succ hk hα, Multiset.mem_cons] at hμ
    rcases hμ with rfl | htail
    · exact False.elim (hμ0 rfl)
    · have hN : ((∑ i : Fin (k + 1), α i : ℕ) : ℝ) =
          ((∑ i : Fin k, α' i : ℕ) : ℝ) + (α (Fin.last k) : ℝ) := by
        rw [Fin.sum_univ_castSucc, Nat.cast_add]
      have hmin_le_nk : (minBlockSize α : ℝ) ≤ ((∑ i : Fin k, α' i : ℕ) : ℝ) := by
        have h0 : minBlockSize α ≤ α (⟨0, hk⟩ : Fin k).castSucc := minBlockSize_le α _
        have hsum : α (⟨0, hk⟩ : Fin k).castSucc ≤ ∑ i : Fin k, α' i :=
          Finset.single_le_sum (f := α') (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ (⟨0, hk⟩ : Fin k))
        exact Nat.cast_le.mpr (h0.trans hsum)
      have hmin_le_last : (minBlockSize α : ℝ) ≤ (α (Fin.last k) : ℝ) :=
        Nat.cast_le.mpr (minBlockSize_le α (Fin.last k))
      rcases Multiset.mem_add.mp htail with hmap | hrep
      · rw [Multiset.mem_map] at hmap
        obtain ⟨θ, hθ_mem, hθ_eq⟩ := hmap
        have hθ0 : θ ≠ 0 := fun h0 ↦ hμn (by linarith)
        by_cases hk1 : k = 1
        · subst hk1
          rw [roots_charpoly_lapMatrix_cGraph_one α'] at hθ_mem
          exact False.elim (hθ0 (Multiset.eq_of_mem_replicate hθ_mem))
        · have hk2 : 2 ≤ k := by omega
          by_cases hθn : θ = ((∑ i : Fin k, α' i : ℕ) : ℝ)
          · have hμ_eq : μ = (α (Fin.last k) : ℝ) := by linarith
            rw [hμ_eq]
            exact ⟨hmin_le_last, by linarith⟩
          · obtain ⟨hlo, hhi⟩ := ih hk2 hα' hθ_mem hθ0 hθn
            have hmin_le : (minBlockSize α : ℝ) ≤ (minBlockSize α' : ℝ) :=
              Nat.cast_le.mpr (minBlockSize_le_castSucc hk α)
            have hmin_nonneg : (0 : ℝ) ≤ (minBlockSize α : ℝ) := Nat.cast_nonneg _
            constructor <;> linarith
      · have hμ_eq : μ = ((∑ i : Fin k, α' i : ℕ) : ℝ) := Multiset.eq_of_mem_replicate hrep
        rw [hμ_eq]
        exact ⟨hmin_le_nk, by linarith⟩

/-- Equivalent eigenvalue-free interval form of `thm:Lgap`: for `2 ≤ m` and `∀ i, 1 ≤ α i`,
no Laplacian eigenvalue of `cGraph α` lies in `(0, α_min) ∪ (n - α_min, n)`. -/
theorem lapMatrix_eigenvalues_cGraph_not_mem_Ioo {m : ℕ} (hm : 2 ≤ m) {α : Fin m → ℕ}
    (hα : ∀ i, 1 ≤ α i) {μ : ℝ} (hμ : μ ∈ ((cGraph α).lapMatrix ℝ).charpoly.roots) :
    μ ∉ Set.Ioo (0 : ℝ) (minBlockSize α) ∪
      Set.Ioo (((∑ i : Fin m, α i : ℕ) : ℝ) - minBlockSize α)
        ((∑ i : Fin m, α i : ℕ) : ℝ) := by
  rintro (⟨h0, hlt⟩ | ⟨hgt, hn⟩)
  · have hmem := lapMatrix_eigenvalues_cGraph_mem_Icc hm hα hμ h0.ne'
      (by
        have hmin_le_n : (minBlockSize α : ℝ) ≤ ((∑ i : Fin m, α i : ℕ) : ℝ) := by
          have h0_le := minBlockSize_le α ⟨0, by omega⟩
          have hsum := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ (⟨0, by omega⟩ : Fin m))
          exact Nat.cast_le.mpr (h0_le.trans hsum)
        linarith)
    linarith
  · have hmem := lapMatrix_eigenvalues_cGraph_mem_Icc hm hα hμ
      (by
        have hmin_pos : (1 : ℝ) ≤ (minBlockSize α : ℝ) := by
          exact_mod_cast one_le_minBlockSize (by omega) hα
        have htwo_real : 2 * (minBlockSize α : ℝ) ≤ ((∑ i : Fin m, α i : ℕ) : ℝ) := by
          exact_mod_cast two_mul_minBlockSize_le_sum hm α
        linarith)
      hn.ne
    linarith

/-- **Theorem (`thm:main`)**: For every connected $\mathcal{C}$-graph `cGraph α` (`2 ≤ m`,
`Even m`, `∀ i, 1 ≤ α i`) on `n = ∑ i, α i` vertices:
1. `0` has multiplicity `1` in `((cGraph α).distLapMatrix ℝ).charpoly.roots`;
2. `n` belongs to `((cGraph α).distLapMatrix ℝ).charpoly.roots`;
3. Every nonzero root `θ` satisfies `θ = n ∨ θ ∈ [n + α_min, 2n - α_min]`;
4. Equivalently, `(0, n) ∪ (n, n + α_min) ∪ (2n - α_min, 2n)` is eigenvalue-free for
   `D^L(cGraph α)`. -/
theorem distLapMatrix_eigenvalues_cGraph_spec {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    let n : ℝ := ((∑ i : Fin m, α i : ℕ) : ℝ)
    Multiset.count (0 : ℝ) ((cGraph α).distLapMatrix ℝ).charpoly.roots = 1 ∧
      n ∈ ((cGraph α).distLapMatrix ℝ).charpoly.roots ∧
      (∀ θ ∈ ((cGraph α).distLapMatrix ℝ).charpoly.roots, θ ≠ 0 →
        θ = n ∨ θ ∈ Set.Icc (n + (minBlockSize α : ℝ)) (2 * n - (minBlockSize α : ℝ))) ∧
      (∀ θ ∈ ((cGraph α).distLapMatrix ℝ).charpoly.roots,
        θ ∉ Set.Ioo (0 : ℝ) n ∪ Set.Ioo n (n + (minBlockSize α : ℝ)) ∪
          Set.Ioo (2 * n - (minBlockSize α : ℝ)) (2 * n)) := by
  intro n
  have hn_pos : (0 : ℝ) < n := by
    have h0 : 0 < ∑ i : Fin m, α i := by
      calc 0 < α ⟨0, by omega⟩ := hα ⟨0, by omega⟩
        _ ≤ ∑ i : Fin m, α i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin m))
    exact Nat.cast_pos.mpr h0
  have hmin_pos : (1 : ℝ) ≤ (minBlockSize α : ℝ) := by
    exact_mod_cast one_le_minBlockSize (by omega) hα
  have hmin_lt_n : (minBlockSize α : ℝ) < n := by
    have htwo_real : 2 * (minBlockSize α : ℝ) ≤ ((∑ i : Fin m, α i : ℕ) : ℝ) := by
      exact_mod_cast two_mul_minBlockSize_le_sum hm α
    change 2 * (minBlockSize α : ℝ) ≤ n at htwo_real
    linarith
  have hDL := roots_charpoly_distLapMatrix_cGraph hm hm_even hα
  have hcount0_L := count_zero_roots_charpoly_lapMatrix_cGraph hm hα
  have hspec_encl :
      ∀ θ ∈ ((cGraph α).distLapMatrix ℝ).charpoly.roots, θ ≠ 0 →
        θ = n ∨ θ ∈ Set.Icc (n + (minBlockSize α : ℝ)) (2 * n - (minBlockSize α : ℝ)) := by
    intro θ hθ hθ0
    rw [hDL, Multiset.mem_cons] at hθ
    rcases hθ with rfl | hmem
    · exact False.elim (hθ0 rfl)
    · rw [Multiset.mem_map] at hmem
      obtain ⟨μ, hμ_erase, hμ_eq⟩ := hmem
      have hμ_mem : μ ∈ ((cGraph α).lapMatrix ℝ).charpoly.roots :=
        Multiset.mem_of_mem_erase hμ_erase
      have hμ0 : μ ≠ 0 := by
        intro h0
        subst h0
        have hcnt_pos : 0 < Multiset.count (0 : ℝ)
            (((cGraph α).lapMatrix ℝ).charpoly.roots.erase 0) :=
          Multiset.count_pos.mpr hμ_erase
        rw [Multiset.count_erase_self, hcount0_L] at hcnt_pos
        exact absurd hcnt_pos (by decide)
      by_cases hμn : μ = n
      · left
        change 2 * n - μ = θ at hμ_eq
        linarith
      · right
        obtain ⟨hlo, hhi⟩ := lapMatrix_eigenvalues_cGraph_mem_Icc hm hα hμ_mem hμ0 hμn
        change 2 * n - μ = θ at hμ_eq
        exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, hspec_encl, ?_⟩
  · have hcnt0 : Multiset.count (0 : ℝ)
        ((((cGraph α).lapMatrix ℝ).charpoly.roots.erase 0).map
          (fun μ ↦ 2 * ((∑ i : Fin m, α i : ℕ) : ℝ) - μ)) = 0 := by
      rw [Multiset.count_eq_zero]
      intro h0_mem
      rw [Multiset.mem_map] at h0_mem
      obtain ⟨μ, hμ_erase, hμ_eq⟩ := h0_mem
      have hμ_le :=
        (le_card_of_mem_roots_charpoly_lapMatrix_cGraph α
          (Multiset.mem_of_mem_erase hμ_erase)).2
      change 2 * n - μ = 0 at hμ_eq
      change μ ≤ n at hμ_le
      linarith
    rw [hDL, Multiset.count_cons_self, hcnt0]
  · rw [hDL, Multiset.mem_cons]
    right
    rw [Multiset.mem_map]
    refine ⟨n, ?_, by ring⟩
    rw [Multiset.mem_erase_of_ne hn_pos.ne']
    exact total_mem_roots_charpoly_lapMatrix_cGraph hm hα
  · intro θ hθ
    by_cases hθ0 : θ = 0
    · subst hθ0
      rintro ((⟨h0, _⟩ | ⟨h0, _⟩) | ⟨h0, _⟩) <;> linarith
    · rcases hspec_encl θ hθ hθ0 with rfl | ⟨hlo, hhi⟩
      · rintro ((⟨_, hlt⟩ | ⟨hlt, _⟩) | ⟨hlt, _⟩) <;> linarith
      · rintro ((⟨_, hlt⟩ | ⟨_, hlt⟩) | ⟨_, hlt⟩) <;> linarith

/-- Tightness example (`ex:main` continued): for `C(4, 3, 2, 2)` (`n = 11`, `α_min = 2`),
`minBlockSize = 2`, the bound `2 * 11 - α_min = 20` is attained in `spec(D^L(C(4, 3, 2, 2)))`,
and every nonzero root belongs to `{11} ∪ [13, 20]`. -/
theorem ex_4_3_2_2_distLap_gap_tight :
    minBlockSize ![4, 3, 2, 2] = 2 ∧
      2 * (11 : ℝ) - (minBlockSize ![4, 3, 2, 2] : ℝ) ∈
        ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.roots ∧
      (20 : ℝ) ∈ ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.roots ∧
      (∀ θ ∈ ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.roots, θ ≠ 0 →
        θ = (11 : ℝ) ∨ θ ∈ Set.Icc (13 : ℝ) 20) := by
  have hmin : minBlockSize ![4, 3, 2, 2] = 2 := by
    refine le_antisymm ?_ ?_
    · simpa using minBlockSize_le ![4, 3, 2, 2] 2
    · obtain ⟨i, hi⟩ := exists_eq_minBlockSize (by decide : 0 < 4) ![4, 3, 2, 2]
      rw [← hi]
      fin_cases i <;> decide
  have h20 : (20 : ℝ) ∈ ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.roots := by
    rw [ex_4_3_2_2_distLap_roots]
    simp
  have htight : 2 * (11 : ℝ) - (minBlockSize ![4, 3, 2, 2] : ℝ) ∈
      ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly.roots := by
    rw [hmin, show (2 : ℝ) * 11 - ((2 : ℕ) : ℝ) = 20 by norm_num]
    exact h20
  have hspec := distLapMatrix_eigenvalues_cGraph_spec (by decide) (by decide) ex_4_3_2_2_hα
  have hsum : ((∑ i : Fin 4, ![4, 3, 2, 2] i : ℕ) : ℝ) = 11 := by
    simp [Fin.sum_univ_four]
  refine ⟨hmin, htight, h20, ?_⟩
  intro θ hθ hθ0
  have h := hspec.2.2.1 θ hθ hθ0
  rw [hsum, hmin] at h
  norm_num at h
  exact h

end EigenvalueFreeIntervals

end Papers.arxiv_2610_08599

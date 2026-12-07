module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Dai and Andriy Prymak,
   "Sampling discretization of the uniform norm for hyperbolic-cross trigonometric polynomials",
   arXiv:2610.07679v1 (Uniform_discretization_version2.tex), https://arxiv.org/abs/2610.07679v1.
   Original paper copyright (c) 2026 Feng Dai and Andriy Prymak, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07679.CommutingProjections
public import Papers.arxiv_2610_07679.DyadicDecomp

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Macro-Partitions and Piecewise-Constant Transfer for Hyperbolic-Cross Polynomials

Formalizes Section 8 preamble and Sections 8.1–8.2 of `Uniform_discretization_version2.tex`
(`arXiv:2610.07679`):

1. **Fine dyadic grid $\Omega = \mathcal{G} = \mathcal{D}_{\mathbf{L}}$, pushforward projection
   $\pi : \mathbb{T}^d \to \Omega$, and $\mathcal{G}$-coarse partitions**:
   canonical projection `gridProj` pushing `haarTorus d` forward to `uniformMeasure (DyadicGrid
   d ℓ₀ L)`, coarsening map `coarsenIndex`, $\mathcal{G}$-coarse regular partitions
   `dyadicPartition`, the $\ell^\infty$ and $L^2$ isometric correspondence (`8-1`), and the
   commuting conditional expectation law derived from `dyadicCondExp_comp` (`7-3`).
2. **Macro-partitions (`\label{lem:macro}`, `\label{eq:macro-r}`)**:
   partition of $[L]_0$ into intervals $I_1, \dots, I_q$, product blocks $C_\beta$, retained
   indices `retainedMacroIndices` ($\mathcal{I}$), upper envelope `macroUpperEnvelope` ($a(\beta)$),
   regularity, cardinality bound $|\mathcal{I}| \le d q^{d - 1}$, commuting projections, active
   simplex refinement, and cell-count bounds (`≤ ℓ₀^d 2^{L + 2d + d(h-1)}` and
   `≤ 2^{4d + 1} ℓ₀^d N^{1 + d/q}`).
3. **Transfer of piecewise-constant approximation (`\label{prop:transfer}`,
   `\label{eq:theta-star}`)**:
   sum space `macroSumSpace` ($V = \sum_{\beta \in \mathcal{I}} H_\beta$), padded $K$-tuple
   `macroPartitionTuple` for applying `abstract_random_norming_iid`, and uniform approximation
   $\|f - F \circ \pi\|_\infty \le (L + 1)^d (2 \pi d \cdot 6^d / \ell_0) \|f\|_\infty$.

## Main declarations

- `DyadicGrid`, `card_dyadicGrid`, `nonempty_dyadicGrid`, `gridProj`, `measurable_gridProj`,
  `gridProj_surjective`, `measurePreserving_gridProj`, `iIndepFun_gridProj`,
  `measurePreserving_gridProj_comp`.
- `coarsenIndex`, `coarsenIndex_gridProj`, `dyadicGridCell`, `card_dyadicGridCell`,
  `dyadicPartition`, `card_cells_dyadicPartition`, `mem_partitionSpace_dyadicPartition_iff`,
  `partitionSpace_dyadicPartition_mono`, `exists_unique_of_constant_on_dyadicBox`,
  `norm_comp_gridProj_le_unifNorm`, `exists_norm_comp_gridProj_eq_unifNorm`,
  `integral_norm_sq_comp_gridProj`, `condExpOp_dyadicPartition_comp`,
  `condExpOp_dyadicPartition_comm`.
- `macroHeight`, `macroInterval`, `macroCell`, `retainedMacroIndices`, `macroUpperEnvelope`,
  `macroPartition`, `card_retainedMacroIndices_le`, `retainedMacroIndices_nonempty`,
  `condExpOp_macroPartition_comm`, `exists_retainedMacroIndex_ge`, `card_cells_macroPartition_le`,
  `card_cells_macroPartition_le_rpow`.
- `macroSumSpace`, `exists_mem_macroSumSpace_norm_sub_le`, `macroPartitionTuple`,
  `sumPartitionSpace_macroPartitionTuple`, `condExpOp_macroPartitionTuple_comm`,
  `two_le_maxPartitionCard_macroPartitionTuple`, `maxPartitionCard_macroPartitionTuple_le`.

## Source correspondence

`Uniform_discretization_version2.tex`:
- Section 8 preamble (lines 2235–2287, `\label{8-1}`): `DyadicGrid`, `gridProj`,
  `measurePreserving_gridProj`, `dyadicPartition`, `exists_unique_of_constant_on_dyadicBox`,
  `integral_norm_sq_comp_gridProj`.
- Section 8.1 (`\label{sec-8-1}`, `\label{eq:abeta}`, `\label{lem:macro}` (a)–(e),
  `\label{eq:macro-r}`, lines 2308–2436): `macroHeight`, `macroInterval`, `macroCell`,
  `retainedMacroIndices`, `macroUpperEnvelope`, `macroPartition`, `card_retainedMacroIndices_le`,
  `condExpOp_macroPartition_comm`, `exists_retainedMacroIndex_ge`, `card_cells_macroPartition_le`,
  `card_cells_macroPartition_le_rpow`.
- Section 8.2 (`\label{prop:transfer}`, `\label{eq:theta-star}`, lines 2440–2504):
  `macroSumSpace`, `exists_mem_macroSumSpace_norm_sub_le`.
- Section 8.3 setup (lines 2578–2596): `macroPartitionTuple`.
-/

namespace Papers.arxiv_2610_07679

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal Papers.arxiv_2610_07679

/-! ### 1. Fine Dyadic Grid $\Omega$, Projection $\pi$, and $\mathcal{G}$-Coarse Partitions -/

section GridPushforwardAndCoarsePartitions

/-- The finite ground set $\Omega = \mathcal{G} = \mathcal{D}_{\mathbf{L}}$ of congruent dyadic
boxes at resolution $L$ with base subdivision parameter $\ell_0$. -/
abbrev DyadicGrid (d ℓ₀ L : ℕ) : Type := Fin d → Fin (ℓ₀ * 2 ^ (L + 1))

/-- Exact cardinality $|\Omega| = (2\ell_0)^d 2^{d L} = (\ell_0 2^{L + 1})^d$. -/
theorem card_dyadicGrid (d ℓ₀ L : ℕ) :
    Fintype.card (DyadicGrid d ℓ₀ L) = (2 * ℓ₀) ^ d * 2 ^ (d * L) := by
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    card_dyadicBoxes ℓ₀ (fun _ : Fin d ↦ L)

/-- For $\ell_0 \ge 1$, the dyadic grid $\Omega = \mathcal{D}_{\mathbf{L}}$ is nonempty. -/
theorem nonempty_dyadicGrid {d ℓ₀ L : ℕ} (hℓ : 1 ≤ ℓ₀) : Nonempty (DyadicGrid d ℓ₀ L) :=
  ⟨fun _ ↦ ⟨0, Nat.mul_pos hℓ (by positivity)⟩⟩

/-- Canonical projection $\pi : \mathbb{T}^d \to \Omega$ sending $x \in \mathbb{T}^d$ to the
unique box of $\mathcal{G} = \mathcal{D}_{\mathbf{L}}$ containing $x$. -/
def gridProj {d ℓ₀ L : ℕ} (hℓ : 1 ≤ ℓ₀) (x : Torus d) : DyadicGrid d ℓ₀ L :=
  dyadicIndex ℓ₀ hℓ (fun _ ↦ L) x

theorem gridProj_def {d ℓ₀ L : ℕ} (hℓ : 1 ≤ ℓ₀) (x : Torus d) :
    gridProj (d := d) (ℓ₀ := ℓ₀) (L := L) hℓ x = dyadicIndex ℓ₀ hℓ (fun _ ↦ L) x := by rfl

/-- The projection $\pi : \mathbb{T}^d \to \Omega$ is measurable. -/
theorem measurable_gridProj (d ℓ₀ L : ℕ) (hℓ : 1 ≤ ℓ₀) :
    Measurable (gridProj (d := d) (ℓ₀ := ℓ₀) (L := L) hℓ) :=
  measurable_dyadicIndex ℓ₀ hℓ (fun _ ↦ L)

/-- Fiber identity $\pi^{-1}(\{Q\}) = Q$ for every box $Q \in \Omega$. -/
theorem preimage_singleton_gridProj {d ℓ₀ L : ℕ} (hℓ : 1 ≤ ℓ₀) (q : DyadicGrid d ℓ₀ L) :
    gridProj hℓ ⁻¹' {q} = dyadicBox ℓ₀ (fun _ ↦ L) q := by
  ext x
  exact (mem_dyadicBox_iff_dyadicIndex_eq hℓ).symm

/-- The projection $\pi : \mathbb{T}^d \to \Omega$ is surjective since every box is nonempty. -/
theorem gridProj_surjective {d ℓ₀ L : ℕ} (hℓ : 1 ≤ ℓ₀) :
    Function.Surjective (gridProj (d := d) (ℓ₀ := ℓ₀) (L := L) hℓ) := fun q ↦ by
  obtain ⟨x, hx⟩ := dyadicBox_nonempty (ℓ₀ := ℓ₀) (n := fun _ : Fin d ↦ L) q
  exact ⟨x, (mem_dyadicBox_iff_dyadicIndex_eq hℓ).mp hx⟩

/-- Pushforward property: $\pi : \mathbb{T}^d \to \Omega$ pushes `haarTorus d` forward to
`uniformMeasure (DyadicGrid d ℓ₀ L)`. -/
theorem measurePreserving_gridProj (d ℓ₀ L : ℕ) (hℓ : 1 ≤ ℓ₀) :
    MeasurePreserving (gridProj (d := d) (ℓ₀ := ℓ₀) (L := L) hℓ) (haarTorus d)
      (uniformMeasure (DyadicGrid d ℓ₀ L)) := by
  refine ⟨measurable_gridProj d ℓ₀ L hℓ, ?_⟩
  ext s hs
  have hsingle : ∀ q : DyadicGrid d ℓ₀ L,
      ((haarTorus d).map (gridProj hℓ)) {q} = uniformMeasure (DyadicGrid d ℓ₀ L) {q} := fun q ↦ by
    rw [Measure.map_apply (measurable_gridProj d ℓ₀ L hℓ) (measurableSet_singleton q),
      preimage_singleton_gridProj, haarTorus_dyadicBox_ennreal,
      uniformMeasure_singleton, card_dyadicGrid]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let S : Finset (DyadicGrid d ℓ₀ L) := s.toFinite.toFinset
  have hs_eq : s = ⋃ q ∈ S, ({q} : Set (DyadicGrid d ℓ₀ L)) := by
    ext q; simp [S]
  have hdisj : (S : Set (DyadicGrid d ℓ₀ L)).PairwiseDisjoint
      (fun q ↦ ({q} : Set (DyadicGrid d ℓ₀ L))) := fun _ _ _ _ hne ↦ by
    simpa [Set.disjoint_singleton] using hne
  rw [hs_eq, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun q _ ↦ hsingle q

/-- Pushing forward independent torus samples via $\pi$ preserves mutual independence. -/
theorem iIndepFun_gridProj {Ωp : Type*} [MeasurableSpace Ωp] {Prob : Measure Ωp}
    {d ℓ₀ L m : ℕ} (hℓ : 1 ≤ ℓ₀) {ξ : Fin m → Ωp → Torus d}
    (hindep : ProbabilityTheory.iIndepFun ξ Prob) :
    ProbabilityTheory.iIndepFun
      (fun i ω ↦ gridProj (d := d) (ℓ₀ := ℓ₀) (L := L) hℓ (ξ i ω)) Prob :=
  hindep.comp (fun _ ↦ gridProj hℓ) (fun _ ↦ measurable_gridProj d ℓ₀ L hℓ)

/-- Pushing forward uniform torus samples via $\pi$ yields uniform samples on $\Omega$. -/
theorem measurePreserving_gridProj_comp {Ωp : Type*} [MeasurableSpace Ωp] {Prob : Measure Ωp}
    {d ℓ₀ L : ℕ} (hℓ : 1 ≤ ℓ₀) {ξ : Ωp → Torus d}
    (hlaw : MeasurePreserving ξ Prob (haarTorus d)) :
    MeasurePreserving (fun ω ↦ gridProj (d := d) (ℓ₀ := ℓ₀) (L := L) hℓ (ξ ω)) Prob
      (uniformMeasure (DyadicGrid d ℓ₀ L)) :=
  (measurePreserving_gridProj d ℓ₀ L hℓ).comp hlaw

/-- Coarsening map sending a level-$L$ box index in $\Omega$ to its parent level-$\mathbf{n}$ box
index whenever $n_i \le L$ for all $i$. -/
def coarsenIndex {d ℓ₀ L : ℕ} {n : Fin d → ℕ} (hn : ∀ i, n i ≤ L)
    (q : DyadicGrid d ℓ₀ L) : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1)) :=
  fun i ↦ ⟨(q i).val / 2 ^ (L - n i), Nat.div_lt_of_lt_mul <| by
    have hpow : ℓ₀ * 2 ^ (L + 1) = 2 ^ (L - n i) * (ℓ₀ * 2 ^ (n i + 1)) := by
      have hni := hn i
      rw [mul_left_comm, ← pow_add, show L - n i + (n i + 1) = L + 1 by omega]
    exact hpow ▸ (q i).isLt⟩

theorem coarsenIndex_def {d ℓ₀ L : ℕ} {n : Fin d → ℕ} (hn : ∀ i, n i ≤ L)
    (q : DyadicGrid d ℓ₀ L) (i : Fin d) :
    (coarsenIndex hn q i).val = (q i).val / 2 ^ (L - n i) := by rfl

/-- Coarsening $\pi(x)$ recovers `dyadicIndex ℓ₀ hℓ n x`. -/
theorem coarsenIndex_gridProj {d ℓ₀ L : ℕ} (hℓ : 1 ≤ ℓ₀) {n : Fin d → ℕ} (hn : ∀ i, n i ≤ L)
    (x : Torus d) : coarsenIndex hn (gridProj hℓ x) = dyadicIndex ℓ₀ hℓ n x := by
  ext i
  rw [coarsenIndex_def, gridProj_def, dyadicIndex_apply, dyadicIndex_apply]
  exact dyadicIndex1_refine hℓ (hn i) (x i)

private lemma coarsenIndex_trans {d ℓ₀ L : ℕ} {m n : Fin d → ℕ} (hmn : ∀ i, m i ≤ n i)
    (hn : ∀ i, n i ≤ L) (hm : ∀ i, m i ≤ L) (q : DyadicGrid d ℓ₀ L) :
    (coarsenIndex hm q : (i : Fin d) → Fin (ℓ₀ * 2 ^ (m i + 1))) =
      fun i ↦ ⟨(coarsenIndex hn q i).val / 2 ^ (n i - m i), Nat.div_lt_of_lt_mul <| by
        have hpow : ℓ₀ * 2 ^ (n i + 1) = 2 ^ (n i - m i) * (ℓ₀ * 2 ^ (m i + 1)) := by
          have h1 := hmn i
          rw [mul_left_comm, ← pow_add, show n i - m i + (m i + 1) = n i + 1 by omega]
        exact hpow ▸ (coarsenIndex hn q i).isLt⟩ := by
  ext i
  simp only [coarsenIndex_def, Nat.div_div_eq_div_mul, ← pow_add]
  have h1 := hmn i
  have h2 := hn i
  rw [show L - n i + (n i - m i) = L - m i by omega]

/-- The cell $\mathcal{C}(Q) \subseteq \Omega$ of fine boxes contained in a coarse box $Q \in
\mathcal{D}_{\mathbf{n}}$. -/
def dyadicGridCell {d ℓ₀ L : ℕ} {n : Fin d → ℕ} (hn : ∀ i, n i ≤ L)
    (j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1))) : Finset (DyadicGrid d ℓ₀ L) :=
  Finset.univ.filter fun q ↦ coarsenIndex hn q = j

theorem mem_dyadicGridCell {d ℓ₀ L : ℕ} {n : Fin d → ℕ} {hn : ∀ i, n i ≤ L}
    {j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1))} {q : DyadicGrid d ℓ₀ L} :
    q ∈ dyadicGridCell hn j ↔ coarsenIndex hn q = j := by
  simp [dyadicGridCell]

private lemma card_filter_div_eq {M R q : ℕ} (hq : q < M) (hR : 0 < R) :
    (Finset.univ.filter fun a : Fin (M * R) ↦ a.val / R = q).card = R := by
  have hbij :
      (Finset.univ.filter fun a : Fin (M * R) ↦ a.val / R = q).card =
        (Finset.univ : Finset (Fin R)).card := by
    refine Finset.card_bij
      (fun a _ ↦ ⟨a.val % R, Nat.mod_lt a.val hR⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      have hmod : a₁.val % R = a₂.val % R := by simpa using congrArg Fin.val heq
      ext
      have h1 := Nat.div_add_mod a₁.val R
      have h2 := Nat.div_add_mod a₂.val R
      rw [← h1, ← h2, ha₁, ha₂, hmod]
    · intro r _
      have hlt : q * R + r.val < M * R := by
        calc q * R + r.val < q * R + R := by omega
          _ = (q + 1) * R := by ring
          _ ≤ M * R := Nat.mul_le_mul_right R hq
      refine ⟨⟨q * R + r.val, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [mul_comm q R, Nat.mul_add_div hR, Nat.div_eq_of_lt r.isLt, add_zero]
      · ext; simp only [mul_comm q R, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  simpa using hbij

/-- Exact cardinality of every coarse cell in $\Omega$:
$|\mathcal{C}(Q)| = \prod_{i=1}^d 2^{L - n_i} = 2^{\sum_{i=1}^d (L - n_i)}$. -/
theorem card_dyadicGridCell {d ℓ₀ L : ℕ} {n : Fin d → ℕ} (hn : ∀ i, n i ≤ L)
    (j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1))) :
    (dyadicGridCell hn j).card = ∏ i : Fin d, 2 ^ (L - n i) := by
  have hpi :
      dyadicGridCell hn j =
        Fintype.piFinset fun i : Fin d ↦
          Finset.univ.filter fun a : Fin (ℓ₀ * 2 ^ (L + 1)) ↦
            a.val / 2 ^ (L - n i) = (j i).val := by
    ext q
    simp only [mem_dyadicGridCell, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, funext_iff, Fin.ext_iff, coarsenIndex_def]
  rw [hpi, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpow : ℓ₀ * 2 ^ (L + 1) = (ℓ₀ * 2 ^ (n i + 1)) * 2 ^ (L - n i) := by
    have hni := hn i
    rw [mul_assoc, ← pow_add, show n i + 1 + (L - n i) = L + 1 by omega]
  have hcast :
      (Finset.univ.filter fun a : Fin (ℓ₀ * 2 ^ (L + 1)) ↦
        a.val / 2 ^ (L - n i) = (j i).val).card =
      (Finset.univ.filter fun a : Fin ((ℓ₀ * 2 ^ (n i + 1)) * 2 ^ (L - n i)) ↦
        a.val / 2 ^ (L - n i) = (j i).val).card := by
    refine Finset.card_bij (fun a _ ↦ ⟨a.val, hpow ▸ a.isLt⟩)
      (fun a ha ↦ by simpa using ha)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b hb ↦ ⟨⟨b.val, hpow.symm ▸ b.isLt⟩, by simpa using hb, by ext; rfl⟩)
  rw [hcast]
  exact card_filter_div_eq (j i).isLt (by positivity)

theorem dyadicGridCell_nonempty {d ℓ₀ L : ℕ} {n : Fin d → ℕ} (hn : ∀ i, n i ≤ L)
    (j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1))) : (dyadicGridCell hn j).Nonempty :=
  Finset.card_pos.mp
    (by rw [card_dyadicGridCell hn j]; exact Finset.prod_pos fun _ _ ↦ by positivity)

theorem dyadicGridCell_injective {d ℓ₀ L : ℕ} {n : Fin d → ℕ} (hn : ∀ i, n i ≤ L) :
    Function.Injective (dyadicGridCell (d := d) (ℓ₀ := ℓ₀) (L := L) hn) := fun j₁ j₂ heq ↦ by
  obtain ⟨q, hq⟩ := dyadicGridCell_nonempty hn j₁
  have h1 := mem_dyadicGridCell.mp hq
  have h2 := mem_dyadicGridCell.mp (heq ▸ hq)
  exact h1.symm.trans h2

/-- The regular partition $\mathcal{D}_{\mathbf{n}}^\Omega$ of $\Omega = \mathcal{D}_{\mathbf{L}}$
induced by $\mathcal{D}_{\mathbf{n}}$ whenever $\mathbf{n} \preceq \mathbf{L}$. -/
def dyadicPartition {d : ℕ} (ℓ₀ L : ℕ) {n : Fin d → ℕ} (hn : ∀ i, n i ≤ L) :
    RegularPartition (DyadicGrid d ℓ₀ L) where
  cells := Finset.univ.image (dyadicGridCell hn)
  cell_nonempty A hA := by
    rcases Finset.mem_image.mp hA with ⟨j, _, rfl⟩
    exact dyadicGridCell_nonempty hn j
  pairwise_disjoint A hA B hB hne := by
    rcases Finset.mem_image.mp hA with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j₂, _, rfl⟩
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    exact hne (congrArg (dyadicGridCell hn)
      ((mem_dyadicGridCell.mp hq₁).symm.trans (mem_dyadicGridCell.mp hq₂)))
  biUnion_eq_univ := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq]
    exact ⟨fun _ ↦ trivial,
      fun _ ↦ ⟨dyadicGridCell hn (coarsenIndex hn q), ⟨coarsenIndex hn q, rfl⟩,
        mem_dyadicGridCell.mpr rfl⟩⟩
  regular A hA := by
    rcases Finset.mem_image.mp hA with ⟨j, _, rfl⟩
    rw [Finset.card_image_of_injective _ (dyadicGridCell_injective hn), Finset.card_univ,
      card_dyadicGridCell hn j, Fintype.card_pi, card_dyadicGrid]
    simp_rw [Fintype.card_fin, pow_succ, show ∀ i : Fin d, ℓ₀ * (2 ^ n i * 2) = 2 * ℓ₀ * 2 ^ n i
      from fun _ ↦ by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, mul_assoc, ← pow_add,
      ← Finset.sum_add_distrib]
    congr 2
    calc ∑ i : Fin d, (n i + (L - n i))
        = ∑ _i : Fin d, L := Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_of_le (hn i)
      _ = d * L := by simp

theorem card_cells_dyadicPartition {d : ℕ} (ℓ₀ L : ℕ) {n : Fin d → ℕ} (hn : ∀ i, n i ≤ L) :
    (dyadicPartition ℓ₀ L hn).cells.card = (2 * ℓ₀) ^ d * 2 ^ (∑ i : Fin d, n i) := by
  change (Finset.univ.image (dyadicGridCell hn)).card = _
  rw [Finset.card_image_of_injective _ (dyadicGridCell_injective hn), Finset.card_univ]
  exact card_dyadicBoxes ℓ₀ n

private lemma cellOf_dyadicPartition {d ℓ₀ L : ℕ} {n : Fin d → ℕ} (hn : ∀ i, n i ≤ L)
    (q : DyadicGrid d ℓ₀ L) :
    (dyadicPartition ℓ₀ L hn).cellOf q = dyadicGridCell hn (coarsenIndex hn q) :=
  (dyadicPartition ℓ₀ L hn).cellOf_eq_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (mem_dyadicGridCell.mpr rfl)

/-- Membership in `partitionSpace (dyadicPartition ℓ₀ L hn)` characterizes functions on
$\Omega$ that factor through `coarsenIndex hn`. -/
theorem mem_partitionSpace_dyadicPartition_iff {d ℓ₀ L : ℕ} {n : Fin d → ℕ} (hn : ∀ i, n i ≤ L)
    (F : DyadicGrid d ℓ₀ L → ℂ) :
    F ∈ partitionSpace (dyadicPartition ℓ₀ L hn) ↔
      ∀ q₁ q₂, coarsenIndex hn q₁ = coarsenIndex hn q₂ → F q₁ = F q₂ := by
  rw [mem_partitionSpace_iff]
  constructor
  · intro h q₁ q₂ hco
    have hmem : dyadicGridCell hn (coarsenIndex hn q₁) ∈ (dyadicPartition ℓ₀ L hn).cells :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact h _ hmem q₁ (mem_dyadicGridCell.mpr rfl) q₂ (mem_dyadicGridCell.mpr hco.symm)
  · intro h A hA q₁ hq₁ q₂ hq₂
    rcases Finset.mem_image.mp hA with ⟨j, _, rfl⟩
    exact h q₁ q₂ ((mem_dyadicGridCell.mp hq₁).trans (mem_dyadicGridCell.mp hq₂).symm)

/-- Monotonicity of cell-constant subspaces under refinement $\mathbf{m} \preceq \mathbf{n}$:
`partitionSpace (dyadicPartition ℓ₀ L hm) ≤ partitionSpace (dyadicPartition ℓ₀ L hn)`. -/
theorem partitionSpace_dyadicPartition_mono {d ℓ₀ L : ℕ} {m n : Fin d → ℕ}
    (hmn : ∀ i, m i ≤ n i) (hn : ∀ i, n i ≤ L) :
    partitionSpace (dyadicPartition ℓ₀ L fun i ↦ (hmn i).trans (hn i)) ≤
      partitionSpace (dyadicPartition ℓ₀ L hn) := by
  intro F hF
  have hm : ∀ i, m i ≤ L := fun i ↦ (hmn i).trans (hn i)
  rw [mem_partitionSpace_dyadicPartition_iff] at hF ⊢
  intro q₁ q₂ hco
  refine hF q₁ q₂ ?_
  rw [coarsenIndex_trans hmn hn hm q₁, coarsenIndex_trans hmn hn hm q₂]
  ext i
  exact congrArg (fun u ↦ (u i).val / 2 ^ (n i - m i)) hco

/-- Correspondence `\label{8-1}`: every function $g : \mathbb{T}^d \to \mathbb{C}$ constant on
the boxes of $\mathcal{D}_{\mathbf{n}}$ ($\mathbf{n} \preceq \mathbf{L}$) factors uniquely as
$g = F \circ \pi$ for a unique $F \in \mathrm{partitionSpace}(\mathcal{D}_{\mathbf{n}}^\Omega)$. -/
theorem exists_unique_of_constant_on_dyadicBox {d ℓ₀ L : ℕ} (hℓ : 1 ≤ ℓ₀) {n : Fin d → ℕ}
    (hn : ∀ i, n i ≤ L) {g : Torus d → ℂ}
    (hconst : ∀ x y : Torus d, dyadicIndex ℓ₀ hℓ n x = dyadicIndex ℓ₀ hℓ n y → g x = g y) :
    ∃! F : DyadicGrid d ℓ₀ L → ℂ,
      F ∈ partitionSpace (dyadicPartition ℓ₀ L hn) ∧ ∀ x : Torus d, F (gridProj hℓ x) = g x := by
  choose rep hrep using fun j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1)) ↦ dyadicBox_nonempty j
  let F : DyadicGrid d ℓ₀ L → ℂ := fun q ↦ g (rep (coarsenIndex hn q))
  have hF_mem : F ∈ partitionSpace (dyadicPartition ℓ₀ L hn) := by
    rw [mem_partitionSpace_dyadicPartition_iff]
    intro q₁ q₂ hco
    simp only [F, hco]
  have hF_eq : ∀ x : Torus d, F (gridProj hℓ x) = g x := fun x ↦ by
    simp only [F, coarsenIndex_gridProj]
    apply hconst
    exact (mem_dyadicBox_iff_dyadicIndex_eq hℓ).mp (hrep (dyadicIndex ℓ₀ hℓ n x))
  refine ⟨F, ⟨hF_mem, hF_eq⟩, fun G ⟨_, hG_eq⟩ ↦ ?_⟩
  ext q
  obtain ⟨x, rfl⟩ := gridProj_surjective hℓ q
  exact (hG_eq x).trans (hF_eq x).symm

/-- Pointwise bound in `\label{8-1}`: $\|F(\pi(x))\| \le \|F\|_{\ell^\infty(\Omega)}$. -/
theorem norm_comp_gridProj_le_unifNorm {d ℓ₀ L : ℕ} (hℓ : 1 ≤ ℓ₀)
    (F : DyadicGrid d ℓ₀ L → ℂ) (x : Torus d) :
    ‖F (gridProj hℓ x)‖ ≤ unifNorm F :=
  norm_apply_le_unifNorm F (gridProj hℓ x)

/-- Attainment of $\|F\|_{\ell^\infty(\Omega)}$ by $F \circ \pi$ (`\label{8-1}`). -/
theorem exists_norm_comp_gridProj_eq_unifNorm {d ℓ₀ L : ℕ} (hℓ : 1 ≤ ℓ₀)
    (F : DyadicGrid d ℓ₀ L → ℂ) :
    ∃ x : Torus d, ‖F (gridProj hℓ x)‖ = unifNorm F := by
  have : Nonempty (DyadicGrid d ℓ₀ L) := nonempty_dyadicGrid hℓ
  obtain ⟨q, _, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun y : DyadicGrid d ℓ₀ L ↦ ‖F y‖₊)
  obtain ⟨x, rfl⟩ := gridProj_surjective hℓ q
  refine ⟨x, ?_⟩
  rw [unifNorm_def, hmax]
  rfl

/-- Isometric $L^2$ identity in `\label{8-1}`:
$\int_{\mathbb{T}^d} |F(\pi(x))|^2 \, d\mu_d(x) = \|F\|_{L^2(\Omega, \mu)}^2$. -/
theorem integral_norm_sq_comp_gridProj {d ℓ₀ L : ℕ} (hℓ : 1 ≤ ℓ₀)
    (F : DyadicGrid d ℓ₀ L → ℂ) :
    ∫ x : Torus d, ‖F (gridProj hℓ x)‖ ^ 2 ∂(haarTorus d) = l2Norm F ^ 2 := by
  have : Nonempty (DyadicGrid d ℓ₀ L) := nonempty_dyadicGrid hℓ
  have hmp := measurePreserving_gridProj d ℓ₀ L hℓ
  have hmeas : Measurable (fun q : DyadicGrid d ℓ₀ L ↦ ‖F q‖ ^ 2) :=
    fun s _ ↦ (Set.toFinite _).measurableSet
  rw [← integral_map (measurable_gridProj d ℓ₀ L hℓ).aemeasurable hmeas.aestronglyMeasurable,
    hmp.map_eq, integral_uniformMeasure, smul_eq_mul, l2Norm_sq]

private lemma integrable_comp_gridProj {d ℓ₀ L : ℕ} (hℓ : 1 ≤ ℓ₀) (F : DyadicGrid d ℓ₀ L → ℂ) :
    Integrable (fun x : Torus d ↦ F (gridProj hℓ x)) (haarTorus d) := by
  have hmeasF : Measurable F := fun s _ ↦ (Set.toFinite (F ⁻¹' s)).measurableSet
  exact Integrable.of_bound (hmeasF.comp (measurable_gridProj d ℓ₀ L hℓ)).aestronglyMeasurable
    (unifNorm F) (Filter.Eventually.of_forall fun x ↦ norm_apply_le_unifNorm F (gridProj hℓ x))

private lemma dyadicCondExp_comp_gridProj {d ℓ₀ L : ℕ} (hℓ : 1 ≤ ℓ₀) {n : Fin d → ℕ}
    (hn : ∀ i, n i ≤ L) (F : DyadicGrid d ℓ₀ L → ℂ) (x : Torus d) :
    dyadicCondExp ℓ₀ hℓ n (fun t ↦ F (gridProj hℓ t)) x =
      condExpOp (dyadicPartition ℓ₀ L hn) F (gridProj hℓ x) := by
  set j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1)) := dyadicIndex ℓ₀ hℓ n x
  have hj_eq : coarsenIndex hn (gridProj hℓ x) = j := coarsenIndex_gridProj hℓ hn x
  have hunion : dyadicBox ℓ₀ n j =
      ⋃ q ∈ dyadicGridCell hn j, dyadicBox ℓ₀ (fun _ ↦ L) q := by
    ext t
    simp only [Set.mem_iUnion, mem_dyadicGridCell, mem_dyadicBox_iff_dyadicIndex_eq hℓ]
    refine ⟨fun ht ↦ ⟨gridProj hℓ t, (coarsenIndex_gridProj hℓ hn t).trans ht, rfl⟩, ?_⟩
    rintro ⟨q, hqj, htq⟩
    calc dyadicIndex ℓ₀ hℓ n t
        = coarsenIndex hn (gridProj hℓ t) := (coarsenIndex_gridProj hℓ hn t).symm
      _ = coarsenIndex hn q := by rw [gridProj_def, htq]
      _ = j := hqj
  have hdisj : (dyadicGridCell hn j : Set (DyadicGrid d ℓ₀ L)).PairwiseDisjoint
      (fun q ↦ dyadicBox ℓ₀ (fun _ ↦ L) q) := fun q₁ _ q₂ _ hne ↦
    Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ hne <|
      ((mem_dyadicBox_iff_dyadicIndex_eq hℓ).mp ht₁).symm.trans
        ((mem_dyadicBox_iff_dyadicIndex_eq hℓ).mp ht₂)
  have hcell (q : DyadicGrid d ℓ₀ L) :
      IntegrableOn (fun t : Torus d ↦ F (gridProj hℓ t)) (dyadicBox ℓ₀ (fun _ ↦ L) q)
        (haarTorus d) ∧
      ∫ t in dyadicBox ℓ₀ (fun _ ↦ L) q, F (gridProj hℓ t) ∂(haarTorus d) =
        ((Fintype.card (DyadicGrid d ℓ₀ L) : ℂ)⁻¹) * F q := by
    refine ⟨(integrable_comp_gridProj hℓ F).integrableOn, ?_⟩
    have hconst : ∀ t ∈ dyadicBox ℓ₀ (fun _ ↦ L) q, F (gridProj hℓ t) = F q := fun t ht ↦ by
      rw [gridProj_def, (mem_dyadicBox_iff_dyadicIndex_eq hℓ).mp ht]
    rw [setIntegral_congr_fun (measurableSet_dyadicBox ℓ₀ (fun _ ↦ L) q) hconst,
      setIntegral_const, haarTorus_dyadicBox q, Complex.real_smul, Complex.ofReal_inv]
    congr 2
    rw [card_dyadicGrid]
    push_cast
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [dyadicCondExp_def, show dyadicIndex ℓ₀ hℓ n x = j from rfl, hunion,
    integral_biUnion_finset (dyadicGridCell hn j)
      (fun q _ ↦ measurableSet_dyadicBox ℓ₀ (fun _ ↦ L) q) hdisj (fun q _ ↦ (hcell q).1),
    Finset.sum_congr rfl fun q _ ↦ (hcell q).2, ← Finset.mul_sum,
    condExpOp_apply, cellOf_dyadicPartition, hj_eq, ← mul_assoc]
  congr 1
  have hreg : ((dyadicPartition ℓ₀ L hn).cells.card : ℂ) *
      ((dyadicGridCell hn j).card : ℂ) = (Fintype.card (DyadicGrid d ℓ₀ L) : ℂ) := by
    exact_mod_cast (dyadicPartition ℓ₀ L hn).regular (dyadicGridCell hn j)
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [card_cells_dyadicPartition ℓ₀ L hn] at hreg
  have hcard : (Fintype.card (DyadicGrid d ℓ₀ L) : ℂ) ≠ 0 := by
    have : Nonempty (DyadicGrid d ℓ₀ L) := nonempty_dyadicGrid hℓ
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hcell_ne : ((dyadicGridCell hn j).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (dyadicGridCell_nonempty hn j).card_pos.ne'
  rw [mul_inv_eq_iff_eq_mul₀ hcard, eq_comm, ← hreg, mul_left_comm, inv_mul_cancel₀ hcell_ne,
    mul_one]

/-- Conditional expectation composition law via `\label{7-3}` (`dyadicCondExp_comp`):
$P_{\mathbf{n}} P_{\mathbf{m}} = P_{\mathbf{m} \wedge \mathbf{n}}$ on $\Omega$. -/
theorem condExpOp_dyadicPartition_comp {d ℓ₀ L : ℕ} (hℓ : 1 ≤ ℓ₀) {m n : Fin d → ℕ}
    (hm : ∀ i, m i ≤ L) (hn : ∀ i, n i ≤ L) :
    condExpOp (dyadicPartition ℓ₀ L hn) ∘ₗ condExpOp (dyadicPartition ℓ₀ L hm) =
      condExpOp (dyadicPartition ℓ₀ L (fun i ↦ (min_le_left (m i) (n i)).trans (hm i))) := by
  refine LinearMap.ext fun F ↦ funext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := gridProj_surjective hℓ q
  simp only [LinearMap.comp_apply]
  have h1 : (fun t : Torus d ↦ condExpOp (dyadicPartition ℓ₀ L hm) F (gridProj hℓ t)) =
      dyadicCondExp ℓ₀ hℓ m (fun t ↦ F (gridProj hℓ t)) :=
    funext fun t ↦ (dyadicCondExp_comp_gridProj hℓ hm F t).symm
  rw [← dyadicCondExp_comp_gridProj hℓ hn (condExpOp (dyadicPartition ℓ₀ L hm) F) x,
    h1, dyadicCondExp_comp hℓ m n (integrable_comp_gridProj hℓ F),
    dyadicCondExp_comp_gridProj hℓ (fun i ↦ (min_le_left (m i) (n i)).trans (hm i)) F x]

/-- Any two $\mathcal{G}$-coarse dyadic conditional expectations commute. -/
theorem condExpOp_dyadicPartition_comm {d ℓ₀ L : ℕ} (hℓ : 1 ≤ ℓ₀) {m n : Fin d → ℕ}
    (hm : ∀ i, m i ≤ L) (hn : ∀ i, n i ≤ L) :
    condExpOp (dyadicPartition ℓ₀ L hm) ∘ₗ condExpOp (dyadicPartition ℓ₀ L hn) =
      condExpOp (dyadicPartition ℓ₀ L hn) ∘ₗ condExpOp (dyadicPartition ℓ₀ L hm) := by
  refine LinearMap.ext fun F ↦ funext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := gridProj_surjective hℓ q
  have h1 := congrFun (LinearMap.congr_fun (condExpOp_dyadicPartition_comp hℓ hn hm) F)
    (gridProj hℓ x)
  have h2 := congrFun (LinearMap.congr_fun (condExpOp_dyadicPartition_comp hℓ hm hn) F)
    (gridProj hℓ x)
  simp only [LinearMap.comp_apply] at h1 h2 ⊢
  rw [h1, h2]
  have hmin : (fun i ↦ min (m i) (n i)) = (fun i ↦ min (n i) (m i)) :=
    funext fun i ↦ min_comm _ _
  have hm1 : ∀ i, min (m i) (n i) ≤ L := fun i ↦ (min_le_left _ _).trans (hm i)
  have hn1 : ∀ i, min (n i) (m i) ≤ L := fun i ↦ (min_le_left _ _).trans (hn i)
  rw [← dyadicCondExp_comp_gridProj hℓ hm1 F x, ← dyadicCondExp_comp_gridProj hℓ hn1 F x]
  simp_rw [hmin]

end GridPushforwardAndCoarsePartitions

/-! ### 2. Macro-Partitions and Lemma 8.1 (`\label{lem:macro}`) -/

section MacroPartitionsSection

/-- Interval length $h = \lceil (L + 1) / q \rceil = (L + q) / q$. -/
def macroHeight (L q : ℕ) : ℕ := (L + q) / q

theorem macroHeight_def (L q : ℕ) : macroHeight L q = (L + q) / q := by rfl

theorem macroHeight_eq_ceil {L q : ℕ} (hq : 1 ≤ q) :
    macroHeight L q = Nat.ceil (((L + 1 : ℕ) : ℝ) / (q : ℝ)) := by
  have hq0 : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by positivity
  have hpos : 1 ≤ macroHeight L q := by rw [macroHeight_def]; exact Nat.div_pos (by omega) hq0
  symm
  rw [Nat.ceil_eq_iff (by omega : macroHeight L q ≠ 0)]
  refine ⟨?_, ?_⟩
  · by_cases h0 : macroHeight L q = 1
    · rw [h0]
      simp only [Nat.sub_self, Nat.cast_zero]
      exact div_pos (by positivity) hqr
    · rw [lt_div_iff₀ hqr]
      have hle : (macroHeight L q - 1) * q < L + 1 := by
        have hdiv : macroHeight L q * q ≤ L + q := by
          rw [macroHeight_def]; exact Nat.div_mul_le_self (L + q) q
        have hmul : macroHeight L q * q = (macroHeight L q - 1) * q + q := by
          calc macroHeight L q * q = (macroHeight L q - 1 + 1) * q := by
                rw [Nat.sub_add_cancel hpos]
            _ = (macroHeight L q - 1) * q + q := by ring
        omega
      exact_mod_cast hle
  · rw [div_le_iff₀ hqr]
    have hge : L + 1 ≤ macroHeight L q * q := by
      have hdiv := Nat.div_add_mod (L + q) q
      have hmod : (L + q) % q < q := Nat.mod_lt _ hq0
      rw [macroHeight_def, mul_comm]
      omega
    exact_mod_cast hge

theorem one_le_macroHeight {L q : ℕ} (hq : 1 ≤ q) : 1 ≤ macroHeight L q := by
  rw [macroHeight_def]; exact Nat.div_pos (by omega) (by omega)

theorem macroHeight_sub_one_lt_div {L q : ℕ} (hq : 1 ≤ q) :
    ((macroHeight L q - 1 : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) / (q : ℝ) := by
  have hqr : (0 : ℝ) < q := by positivity
  rw [macroHeight_eq_ceil hq, Nat.cast_sub (by
    have hpos : 0 < ((L + 1 : ℕ) : ℝ) / (q : ℝ) := div_pos (by positivity) hqr
    exact Nat.ceil_pos.mpr hpos), Nat.cast_one, sub_lt_iff_lt_add]
  exact Nat.ceil_lt_add_one (by positivity)

theorem le_mul_macroHeight {L q : ℕ} (hq : 1 ≤ q) : L + 1 ≤ q * macroHeight L q := by
  have hmod := Nat.div_add_mod (L + q) q
  have hlt : (L + q) % q < q := Nat.mod_lt _ (by omega)
  rw [macroHeight_def]
  omega

theorem mul_macroHeight_le {L q : ℕ} (hq : 1 ≤ q) (hq_sq : q ^ 2 ≤ L + 1) :
    (q - 1) * macroHeight L q ≤ L := by
  have hpos : 1 ≤ macroHeight L q := one_le_macroHeight hq
  have hq_le_h : q ≤ macroHeight L q := by
    rw [macroHeight_def, Nat.le_div_iff_mul_le (by omega)]
    calc q * q = q ^ 2 := by ring
      _ ≤ L + 1 := hq_sq
      _ ≤ L + q := by omega
  have hq_mul : q * (macroHeight L q - 1) ≤ L := by
    have hdiv : macroHeight L q * q ≤ L + q := by
      rw [macroHeight_def]; exact Nat.div_mul_le_self (L + q) q
    have hmul : macroHeight L q * q = q * (macroHeight L q - 1) + q := by
      calc macroHeight L q * q = q * (macroHeight L q - 1 + 1) := by
            rw [mul_comm, Nat.sub_add_cancel hpos]
        _ = q * (macroHeight L q - 1) + q := by ring
    omega
  calc (q - 1) * macroHeight L q = macroHeight L q * q - macroHeight L q := by
        rw [Nat.sub_mul, one_mul, mul_comm]
    _ ≤ macroHeight L q * q - q := Nat.sub_le_sub_left hq_le_h _
    _ = q * (macroHeight L q - 1) := by
        have hmul : macroHeight L q * q = q * (macroHeight L q - 1) + q := by
          calc macroHeight L q * q = q * (macroHeight L q - 1 + 1) := by
                rw [mul_comm, Nat.sub_add_cancel hpos]
            _ = q * (macroHeight L q - 1) + q := by ring
        omega
    _ ≤ L := hq_mul

/-- The $k$-th consecutive interval $I_{k+1} \subseteq [L]_0$ of length at most
$h = \lceil (L + 1) / q \rceil$. -/
def macroInterval (L q : ℕ) (k : Fin q) : Finset ℕ :=
  Finset.Ico (k.val * macroHeight L q) (min ((k.val + 1) * macroHeight L q) (L + 1))

theorem macroInterval_def (L q : ℕ) (k : Fin q) :
    macroInterval L q k =
      Finset.Ico (k.val * macroHeight L q) (min ((k.val + 1) * macroHeight L q) (L + 1)) := by rfl

theorem mem_macroInterval {L q : ℕ} {k : Fin q} {n : ℕ} :
    n ∈ macroInterval L q k ↔
      k.val * macroHeight L q ≤ n ∧ n < (k.val + 1) * macroHeight L q ∧ n ≤ L := by
  simp only [macroInterval_def, Finset.mem_Ico, lt_min_iff, Nat.lt_succ_iff]

theorem card_macroInterval_le (L q : ℕ) (k : Fin q) :
    (macroInterval L q k).card ≤ macroHeight L q := by
  rw [macroInterval_def, Nat.card_Ico]
  exact (Nat.sub_le_sub_right (min_le_left _ _) _).trans_eq (by
    rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left])

theorem card_macroInterval_eq_of_lt {L q : ℕ} (hq : 1 ≤ q) (hq_sq : q ^ 2 ≤ L + 1)
    {k : Fin q} (hk : k.val + 1 < q) :
    (macroInterval L q k).card = macroHeight L q := by
  have h1 : (k.val + 1) * macroHeight L q ≤ (q - 1) * macroHeight L q :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (k.val + 1) * macroHeight L q ≤ L + 1 :=
    h1.trans ((mul_macroHeight_le hq hq_sq).trans (by omega))
  rw [macroInterval_def, Nat.card_Ico, min_eq_left h2, Nat.add_mul, one_mul,
    Nat.add_sub_cancel_left]

/-- Every $n \le L$ belongs to a unique interval $I_{k+1}$. -/
theorem exists_mem_macroInterval {L q n : ℕ} (hq : 1 ≤ q) (hn : n ≤ L) :
    ∃ k : Fin q, n ∈ macroInterval L q k := by
  set h := macroHeight L q
  have hh : 0 < h := one_le_macroHeight hq
  have hlt_qh : n < q * h := hn.trans_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self L)
    (le_mul_macroHeight hq))
  have hk_lt : n / h < q := Nat.div_lt_of_lt_mul (mul_comm q h ▸ hlt_qh)
  refine ⟨⟨n / h, hk_lt⟩, mem_macroInterval.mpr ⟨Nat.div_mul_le_self n h, ?_, hn⟩⟩
  rw [Nat.add_mul, one_mul]
  exact Nat.lt_div_mul_add hh

/-- Product macro-box $C_\beta = I_{\beta_1} \times \cdots \times I_{\beta_d} \subseteq [L]_0^d$. -/
def macroCell {d : ℕ} (L q : ℕ) (β : Fin d → Fin q) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ macroInterval L q (β i)

theorem macroCell_def {d : ℕ} (L q : ℕ) (β : Fin d → Fin q) :
    macroCell L q β = Fintype.piFinset fun i ↦ macroInterval L q (β i) := by rfl

theorem mem_macroCell {d L q : ℕ} {β : Fin d → Fin q} {n : Fin d → ℕ} :
    n ∈ macroCell L q β ↔ ∀ i : Fin d, n i ∈ macroInterval L q (β i) :=
  by rw [macroCell_def]; exact Fintype.mem_piFinset

/-- Retained macro-indices $\mathcal{I} = \{\beta \in \{1,\dots,q\}^d : C_\beta \cap S_{L+d} \ne
\emptyset\}$. -/
def retainedMacroIndices (d L q : ℕ) : Finset (Fin d → Fin q) :=
  Finset.univ.filter fun β ↦ (macroCell L q β ∩ simplexBoundary d L).Nonempty

theorem retainedMacroIndices_def (d L q : ℕ) :
    retainedMacroIndices d L q =
      Finset.univ.filter fun β ↦ (macroCell L q β ∩ simplexBoundary d L).Nonempty := by rfl

theorem mem_retainedMacroIndices {d L q : ℕ} {β : Fin d → Fin q} :
    β ∈ retainedMacroIndices d L q ↔ (macroCell L q β ∩ simplexBoundary d L).Nonempty := by
  simp [retainedMacroIndices_def]

/-- Upper envelope $a(\beta)_j = \max \{n_j : \mathbf{n} \in C_\beta \cap S_{L+d}\}$. -/
def macroUpperEnvelope {d : ℕ} (L q : ℕ) (β : Fin d → Fin q) : Fin d → ℕ :=
  fun j ↦ (macroCell L q β ∩ simplexBoundary d L).sup fun n ↦ n j

theorem macroUpperEnvelope_def {d : ℕ} (L q : ℕ) (β : Fin d → Fin q) (j : Fin d) :
    macroUpperEnvelope L q β j = (macroCell L q β ∩ simplexBoundary d L).sup fun n ↦ n j := by rfl

theorem le_macroUpperEnvelope {d L q : ℕ} {β : Fin d → Fin q} {n : Fin d → ℕ}
    (hn : n ∈ macroCell L q β ∩ simplexBoundary d L) (j : Fin d) :
    n j ≤ macroUpperEnvelope L q β j := by
  rw [macroUpperEnvelope_def]
  exact Finset.le_sup (f := fun m : Fin d → ℕ ↦ m j) hn

theorem macroUpperEnvelope_le {d : ℕ} (L q : ℕ) (β : Fin d → Fin q) (j : Fin d) :
    macroUpperEnvelope L q β j ≤ L := by
  rw [macroUpperEnvelope_def]
  exact Finset.sup_le fun n hn ↦ (mem_simplexBoundary.mp (Finset.mem_inter.mp hn).2).1 j

theorem macroUpperEnvelope_mem_macroCell {d L q : ℕ} {β : Fin d → Fin q}
    (hβ : β ∈ retainedMacroIndices d L q) :
    macroUpperEnvelope L q β ∈ macroCell L q β := by
  obtain ⟨n₀, hn₀⟩ := mem_retainedMacroIndices.mp hβ
  rw [mem_macroCell]
  intro j
  have hlo : (β j).val * macroHeight L q ≤ macroUpperEnvelope L q β j :=
    (mem_macroInterval.mp (mem_macroCell.mp (Finset.mem_inter.mp hn₀).1 j)).1.trans
      (le_macroUpperEnvelope hn₀ j)
  have hhi : macroUpperEnvelope L q β j < ((β j).val + 1) * macroHeight L q := by
    have hq : 1 ≤ q := Nat.zero_lt_of_lt (β j).isLt
    have hh : 0 < macroHeight L q := one_le_macroHeight hq
    rw [macroUpperEnvelope_def]
    refine (Finset.sup_lt_iff (Nat.mul_pos (Nat.succ_pos _) hh)).mpr fun n hn ↦ ?_
    exact (mem_macroInterval.mp (mem_macroCell.mp (Finset.mem_inter.mp hn).1 j)).2.1
  exact mem_macroInterval.mpr ⟨hlo, hhi, macroUpperEnvelope_le L q β j⟩

/-- The regular $\mathcal{G}$-coarse macro-partition $\mathcal{Q}_\beta = \mathcal{D}_{a(\beta)}$
on $\Omega = \mathcal{D}_{\mathbf{L}}$. -/
def macroPartition {d : ℕ} (ℓ₀ L q : ℕ) (_hℓ : 1 ≤ ℓ₀) (β : Fin d → Fin q) :
    RegularPartition (DyadicGrid d ℓ₀ L) :=
  dyadicPartition ℓ₀ L (macroUpperEnvelope_le L q β)

theorem card_cells_macroPartition {d ℓ₀ L q : ℕ} (hℓ : 1 ≤ ℓ₀) (β : Fin d → Fin q) :
    (macroPartition ℓ₀ L q hℓ β).cells.card =
      (2 * ℓ₀) ^ d * 2 ^ (∑ i : Fin d, macroUpperEnvelope L q β i) :=
  card_cells_dyadicPartition ℓ₀ L (macroUpperEnvelope_le L q β)

/-- Lemma 8.1(b) (`\label{lem:macro}`): $|\mathcal{I}| \le d q^{d - 1}$ for $d \ge 1$, $q \ge 1$. -/
theorem card_retainedMacroIndices_le {d L q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    (retainedMacroIndices d L q).card ≤ d * q ^ (d - 1) := by
  set h := macroHeight L q
  have hh : 0 < h := one_le_macroHeight hq
  set q₀ : ℕ := (L + d) / h
  have hbounds : ∀ β ∈ retainedMacroIndices d L q,
      ∑ i : Fin d, (β i).val ≤ q₀ ∧ q₀ < (∑ i : Fin d, (β i).val) + d := fun β hβ ↦ by
    obtain ⟨n, hn⟩ := mem_retainedMacroIndices.mp hβ
    rw [Finset.mem_inter, mem_macroCell, mem_simplexBoundary] at hn
    have hlo : h * ∑ i : Fin d, (β i).val ≤ L + d := by
      rw [Finset.mul_sum, ← hn.2.2]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [mul_comm]; exact (mem_macroInterval.mp (hn.1 i)).1
    have hhi : L + d < h * ((∑ i : Fin d, (β i).val) + d) := by
      rw [← hn.2.2, mul_add, Finset.mul_sum,
        show h * d = ∑ _i : Fin d, h by simp [Finset.sum_const, mul_comm],
        ← Finset.sum_add_distrib]
      have hdpos : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      refine Finset.sum_lt_sum_of_nonempty hdpos fun i _ ↦ ?_
      have hi := (mem_macroInterval.mp (hn.1 i)).2.1
      rw [Nat.add_mul, one_mul, mul_comm] at hi
      exact hi
    refine ⟨(Nat.le_div_iff_mul_le hh).mpr (by rw [mul_comm]; exact hlo), ?_⟩
    have hmul : q₀ * h ≤ L + d := Nat.div_mul_le_self (L + d) h
    have hlt_h : q₀ * h < ((∑ i : Fin d, (β i).val) + d) * h :=
      hmul.trans_lt (by rw [mul_comm]; exact hhi)
    exact Nat.lt_of_mul_lt_mul_right hlt_h
  let target := (Finset.univ : Finset ((Fin (d - 1) → Fin q) × Fin d))
  let f : (β : Fin d → Fin q) → β ∈ retainedMacroIndices d L q →
      (Fin (d - 1) → Fin q) × Fin d := fun β hβ ↦
    (fun i ↦ β ⟨i.val, by omega⟩, ⟨q₀ - ∑ i : Fin d, (β i).val, by
      have hb := hbounds β hβ
      omega⟩)
  have hinj : ∀ β₁ (h₁ : β₁ ∈ retainedMacroIndices d L q)
      β₂ (h₂ : β₂ ∈ retainedMacroIndices d L q),
      f β₁ h₁ = f β₂ h₂ → β₁ = β₂ := fun β₁ h₁ β₂ h₂ heq ↦ by
    have hfst : (fun i : Fin (d - 1) ↦ β₁ ⟨i.val, by omega⟩) =
        fun i : Fin (d - 1) ↦ β₂ ⟨i.val, by omega⟩ := congrArg Prod.fst heq
    have hsnd : q₀ - ∑ i : Fin d, (β₁ i).val = q₀ - ∑ i : Fin d, (β₂ i).val :=
      congrArg (fun p ↦ p.2.val) heq
    have hb₁ := (hbounds β₁ h₁).1
    have hb₂ := (hbounds β₂ h₂).1
    have hsum_eq : ∑ i : Fin d, (β₁ i).val = ∑ i : Fin d, (β₂ i).val := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    have hfst' : (fun i : Fin m ↦ β₁ ⟨i.val, by omega⟩) =
        fun i : Fin m ↦ β₂ ⟨i.val, by omega⟩ :=
      funext fun i ↦ congrFun hfst ⟨i.val, by omega⟩
    have hlast : (β₁ (Fin.last m)).val = (β₂ (Fin.last m)).val := by
      have h1 := Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ (β₁ i).val)
      have h2 := Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ (β₂ i).val)
      have hpart : ∑ i : Fin m, (β₁ i.castSucc).val = ∑ i : Fin m, (β₂ i.castSucc).val :=
        Finset.sum_congr rfl fun i _ ↦ congrArg Fin.val (congrFun hfst' i)
      omega
    ext i
    refine Fin.lastCases hlast (fun j ↦ ?_) i
    exact congrArg Fin.val (congrFun hfst' j)
  let g : (Fin d → Fin q) → (Fin (d - 1) → Fin q) × Fin d := fun β ↦
    if h : β ∈ retainedMacroIndices d L q then f β h else (fun _ ↦ ⟨0, hq⟩, ⟨0, hd⟩)
  have hmaps : Set.MapsTo g (retainedMacroIndices d L q : Set (Fin d → Fin q))
      (target : Set ((Fin (d - 1) → Fin q) × Fin d)) :=
    fun _ _ ↦ Finset.mem_univ _
  have hinj' : Set.InjOn g (retainedMacroIndices d L q : Set (Fin d → Fin q)) := by
    intro β₁ h₁ β₂ h₂ heq
    rw [Finset.mem_coe] at h₁ h₂
    dsimp only [g] at heq
    simp only [h₁, h₂, ↓reduceDIte] at heq
    exact hinj β₁ h₁ β₂ h₂ heq
  have hcard := Finset.card_le_card_of_injOn g hmaps hinj'
  simpa [target, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, mul_comm] using hcard

/-- For $d \ge 2$, $L \ge 2$, and $q \ge 1$, the retained index set $\mathcal{I}$ is nonempty. -/
theorem retainedMacroIndices_nonempty {d L q : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) (hq : 1 ≤ q) :
    (retainedMacroIndices d L q).Nonempty := by
  have h0 : (0 : Fin d → ℕ) ∈ activeSimplex d L :=
    mem_activeSimplex.mpr ⟨fun _ ↦ Nat.zero_le L, by simp; omega⟩
  obtain ⟨m, hm, _⟩ := exists_mem_simplexBoundary_ge hd hL h0
  choose β hβ using fun i : Fin d ↦
    exists_mem_macroInterval hq ((mem_simplexBoundary.mp hm).1 i)
  exact ⟨β, mem_retainedMacroIndices.mpr ⟨m, Finset.mem_inter.mpr ⟨mem_macroCell.mpr hβ, hm⟩⟩⟩

/-- Lemma 8.1(c) (`\label{lem:macro}`): the conditional expectation operators $P_\beta$
associated to $\mathcal{Q}_\beta$ pairwise commute. -/
theorem condExpOp_macroPartition_comm {d ℓ₀ L q : ℕ} (hℓ : 1 ≤ ℓ₀)
    (β₁ β₂ : Fin d → Fin q) :
    condExpOp (macroPartition ℓ₀ L q hℓ β₁) ∘ₗ condExpOp (macroPartition ℓ₀ L q hℓ β₂) =
      condExpOp (macroPartition ℓ₀ L q hℓ β₂) ∘ₗ condExpOp (macroPartition ℓ₀ L q hℓ β₁) :=
  condExpOp_dyadicPartition_comm hℓ (macroUpperEnvelope_le L q β₁) (macroUpperEnvelope_le L q β₂)

/-- Lemma 8.1(d) (`\label{lem:macro}`): every $\mathbf{t} \in M_{L+d} \cup S_{L+d}$ satisfies
$\mathbf{t} \preceq a(\beta)$ for some $\beta \in \mathcal{I}$. -/
theorem exists_retainedMacroIndex_ge {d L q : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) (hq : 1 ≤ q)
    {t : Fin d → ℕ} (ht : t ∈ activeSimplex d L ∪ simplexBoundary d L) :
    ∃ β ∈ retainedMacroIndices d L q, ∀ i : Fin d, t i ≤ macroUpperEnvelope L q β i := by
  have hs : ∃ s ∈ simplexBoundary d L, ∀ i : Fin d, t i ≤ s i := by
    rcases Finset.mem_union.mp ht with hM | hS
    · exact exists_mem_simplexBoundary_ge hd hL hM
    · exact ⟨t, hS, fun _ ↦ le_rfl⟩
  obtain ⟨s, hs_mem, hts⟩ := hs
  choose β hβ using fun i : Fin d ↦
    exists_mem_macroInterval hq ((mem_simplexBoundary.mp hs_mem).1 i)
  have hs_cell : s ∈ macroCell L q β ∩ simplexBoundary d L :=
    Finset.mem_inter.mpr ⟨mem_macroCell.mpr hβ, hs_mem⟩
  exact ⟨β, mem_retainedMacroIndices.mpr ⟨s, hs_cell⟩,
    fun i ↦ (hts i).trans (le_macroUpperEnvelope hs_cell i)⟩

/-- Lemma 8.1(d) refinement: if $\mathbf{t} \preceq a(\beta)$, then $\mathcal{Q}_\beta$ refines
$\mathcal{D}_{\mathbf{t}}$, so `partitionSpace (dyadicPartition ℓ₀ L ht) ≤ partitionSpace
(macroPartition ℓ₀ L q hℓ β)`. -/
theorem partitionSpace_dyadicPartition_le_macroPartition {d ℓ₀ L q : ℕ} (hℓ : 1 ≤ ℓ₀)
    {t : Fin d → ℕ} {β : Fin d → Fin q} (htβ : ∀ i : Fin d, t i ≤ macroUpperEnvelope L q β i) :
    partitionSpace
        (dyadicPartition ℓ₀ L (fun i ↦ (htβ i).trans (macroUpperEnvelope_le L q β i))) ≤
      partitionSpace (macroPartition ℓ₀ L q hℓ β) :=
  partitionSpace_dyadicPartition_mono htβ (macroUpperEnvelope_le L q β)

/-- Lemma 8.1(e) (`\label{lem:macro}`), first bound:
$|\mathcal{Q}_\beta| \le \ell_0^d 2^{L + 2d + d(h - 1)}$ for every $\beta \in \mathcal{I}$. -/
theorem card_cells_macroPartition_le {d ℓ₀ L q : ℕ} (hℓ : 1 ≤ ℓ₀) (hq : 1 ≤ q)
    {β : Fin d → Fin q} (hβ : β ∈ retainedMacroIndices d L q) :
    (macroPartition ℓ₀ L q hℓ β).cells.card ≤
      ℓ₀ ^ d * 2 ^ (L + 2 * d + d * (macroHeight L q - 1)) := by
  obtain ⟨n, hn⟩ := mem_retainedMacroIndices.mp hβ
  have hcell := mem_macroCell.mp (Finset.mem_inter.mp hn).1
  have hS := (mem_simplexBoundary.mp (Finset.mem_inter.mp hn).2).2
  have ha_cell := mem_macroCell.mp (macroUpperEnvelope_mem_macroCell hβ)
  have hdiff : ∀ i : Fin d, macroUpperEnvelope L q β i ≤ n i + (macroHeight L q - 1) := fun i ↦ by
    have h1 := (mem_macroInterval.mp (hcell i)).1
    have h2 := (mem_macroInterval.mp (ha_cell i)).2.1
    have hh : 1 ≤ macroHeight L q := one_le_macroHeight hq
    rw [Nat.add_mul, one_mul] at h2
    omega
  have hsum : ∑ i : Fin d, macroUpperEnvelope L q β i ≤
      L + d + d * (macroHeight L q - 1) := by
    calc ∑ i : Fin d, macroUpperEnvelope L q β i
        ≤ ∑ i : Fin d, (n i + (macroHeight L q - 1)) :=
          Finset.sum_le_sum fun i _ ↦ hdiff i
      _ = ∑ i : Fin d, n i + ∑ _i : Fin d, (macroHeight L q - 1) := Finset.sum_add_distrib
      _ = L + d + d * (macroHeight L q - 1) := by
          rw [hS]; simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [card_cells_macroPartition hℓ β, mul_pow]
  calc 2 ^ d * ℓ₀ ^ d * 2 ^ (∑ i : Fin d, macroUpperEnvelope L q β i)
      ≤ 2 ^ d * ℓ₀ ^ d * 2 ^ (L + d + d * (macroHeight L q - 1)) := by gcongr
    _ = ℓ₀ ^ d * (2 ^ d * 2 ^ (L + d + d * (macroHeight L q - 1))) := by ring
    _ = ℓ₀ ^ d * 2 ^ (L + 2 * d + d * (macroHeight L q - 1)) := by
        rw [← pow_add]; congr 2; ring

/-- Lemma 8.1(e) (`\label{eq:macro-r}`): for $N \ge 2$, $L = \lceil \log_2 N \rceil$, $q \ge 1$,
and $\beta \in \mathcal{I}$, $|\mathcal{Q}_\beta| \le 2^{4 d + 1} \ell_0^d N^{1 + d / q}$. -/
theorem card_cells_macroPartition_le_rpow {d ℓ₀ N q : ℕ} (hℓ : 1 ≤ ℓ₀) (hN : 2 ≤ N)
    (hq : 1 ≤ q) {β : Fin d → Fin q} (hβ : β ∈ retainedMacroIndices d (Nat.clog 2 N) q) :
    ((macroPartition ℓ₀ (Nat.clog 2 N) q hℓ β).cells.card : ℝ) ≤
      (2 : ℝ) ^ (4 * d + 1) * (ℓ₀ : ℝ) ^ d * (N : ℝ) ^ (1 + (d : ℝ) / (q : ℝ)) := by
  set L := Nat.clog 2 N
  set h := macroHeight L q
  have hcast : ((macroPartition ℓ₀ L q hℓ β).cells.card : ℝ) ≤
      (ℓ₀ : ℝ) ^ d * (2 : ℝ) ^ ((L + 2 * d + d * (h - 1) : ℕ) : ℝ) := by
    have hnat : ((macroPartition ℓ₀ L q hℓ β).cells.card : ℝ) ≤
        ((ℓ₀ ^ d * 2 ^ (L + 2 * d + d * (h - 1)) : ℕ) : ℝ) := by
      exact_mod_cast card_cells_macroPartition_le hℓ hq hβ
    refine hnat.trans_eq ?_
    rw [Real.rpow_natCast]
    push_cast; rfl
  have hh_lt : ((h - 1 : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) / (q : ℝ) :=
    macroHeight_sub_one_lt_div hq
  have hexp_lt : ((L + 2 * d + d * (h - 1) : ℕ) : ℝ) ≤
      (2 * (d : ℝ) + (d : ℝ) / (q : ℝ)) + (L : ℝ) * (1 + (d : ℝ) / (q : ℝ)) := by
    push_cast at hh_lt ⊢
    have h1 : (d : ℝ) * ((h - 1 : ℕ) : ℝ) ≤ (d : ℝ) * (((L : ℝ) + 1) / (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hh_lt.le (Nat.cast_nonneg d)
    have hlin : (d : ℝ) * (((L : ℝ) + 1) / (q : ℝ)) =
        (d : ℝ) / (q : ℝ) + (L : ℝ) * ((d : ℝ) / (q : ℝ)) := by ring
    linarith
  have h2L : (2 : ℝ) ^ (L : ℝ) ≤ 2 * (N : ℝ) := by
    have hL_lt : 2 ^ (L - 1) < N := two_pow_clog_sub_one_lt hN
    have hL1 : 1 ≤ L := Nat.clog_pos (by omega) (by omega)
    have hnat : 2 ^ L ≤ 2 * N := by
      calc 2 ^ L = 2 * 2 ^ (L - 1) := by
            conv_lhs => rw [show L = 1 + (L - 1) by omega, pow_add, pow_one]
        _ ≤ 2 * N := Nat.mul_le_mul_left 2 hL_lt.le
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hexp_pos : 0 ≤ 1 + (d : ℝ) / (q : ℝ) := by positivity
  have hdq_le : (d : ℝ) / (q : ℝ) ≤ (d : ℝ) :=
    div_le_self (Nat.cast_nonneg d) (by exact_mod_cast hq)
  calc ((macroPartition ℓ₀ L q hℓ β).cells.card : ℝ)
      ≤ (ℓ₀ : ℝ) ^ d * (2 : ℝ) ^ ((L + 2 * d + d * (h - 1) : ℕ) : ℝ) := hcast
    _ ≤ (ℓ₀ : ℝ) ^ d * (2 : ℝ) ^ ((2 * (d : ℝ) + (d : ℝ) / (q : ℝ)) +
          (L : ℝ) * (1 + (d : ℝ) / (q : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_lt) (by positivity)
    _ = (ℓ₀ : ℝ) ^ d * ((2 : ℝ) ^ (2 * (d : ℝ) + (d : ℝ) / (q : ℝ)) *
          ((2 : ℝ) ^ (L : ℝ)) ^ (1 + (d : ℝ) / (q : ℝ))) := by
        rw [Real.rpow_add two_pos, Real.rpow_mul two_pos.le]
    _ ≤ (ℓ₀ : ℝ) ^ d * ((2 : ℝ) ^ (2 * (d : ℝ) + (d : ℝ) / (q : ℝ)) *
          (2 * (N : ℝ)) ^ (1 + (d : ℝ) / (q : ℝ))) := by
        gcongr
    _ = (2 : ℝ) ^ (2 * (d : ℝ) + 2 * ((d : ℝ) / (q : ℝ)) + 1) *
          (ℓ₀ : ℝ) ^ d * (N : ℝ) ^ (1 + (d : ℝ) / (q : ℝ)) := by
        rw [Real.mul_rpow two_pos.le hNpos.le,
          show (ℓ₀ : ℝ) ^ d * ((2 : ℝ) ^ (2 * (d : ℝ) + (d : ℝ) / (q : ℝ)) *
              ((2 : ℝ) ^ (1 + (d : ℝ) / (q : ℝ)) * (N : ℝ) ^ (1 + (d : ℝ) / (q : ℝ)))) =
            ((2 : ℝ) ^ (2 * (d : ℝ) + (d : ℝ) / (q : ℝ)) * (2 : ℝ) ^ (1 + (d : ℝ) / (q : ℝ))) *
              (ℓ₀ : ℝ) ^ d * (N : ℝ) ^ (1 + (d : ℝ) / (q : ℝ)) by ring,
          ← Real.rpow_add two_pos]
        congr 3; ring
    _ ≤ (2 : ℝ) ^ (4 * d + 1) * (ℓ₀ : ℝ) ^ d * (N : ℝ) ^ (1 + (d : ℝ) / (q : ℝ)) := by
        gcongr
        rw [← Real.rpow_natCast (2 : ℝ) (4 * d + 1)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast; linarith

end MacroPartitionsSection

/-! ### 3. Sum Space $V$, Padded $K$-Tuple, and Approximation Transfer (`\label{prop:transfer}`) -/

section TransferApproximation

theorem two_le_clog_of_four_le {N : ℕ} (hN : 4 ≤ N) : 2 ≤ Nat.clog 2 N := by
  by_contra hlt
  have hle : Nat.clog 2 N ≤ 1 := by omega
  have hpow : N ≤ 2 ^ 1 := (le_two_pow_clog N).trans (Nat.pow_le_pow_right (by omega) hle)
  omega

/-- The sum space $V = \sum_{\beta \in \mathcal{I}} H_\beta$ on
$\Omega = \mathcal{D}_{\mathbf{L}}$. -/
def macroSumSpace {d : ℕ} (ℓ₀ L q : ℕ) (hℓ : 1 ≤ ℓ₀) :
    Submodule ℂ (DyadicGrid d ℓ₀ L → ℂ) :=
  ⨆ β ∈ retainedMacroIndices d L q, partitionSpace (macroPartition ℓ₀ L q hℓ β)

theorem macroSumSpace_def {d : ℕ} (ℓ₀ L q : ℕ) (hℓ : 1 ≤ ℓ₀) :
    macroSumSpace (d := d) ℓ₀ L q hℓ =
      ⨆ β ∈ retainedMacroIndices d L q, partitionSpace (macroPartition ℓ₀ L q hℓ β) := by rfl

theorem partitionSpace_macroPartition_le_macroSumSpace {d ℓ₀ L q : ℕ} (hℓ : 1 ≤ ℓ₀)
    {β : Fin d → Fin q} (hβ : β ∈ retainedMacroIndices d L q) :
    partitionSpace (macroPartition ℓ₀ L q hℓ β) ≤ macroSumSpace ℓ₀ L q hℓ := by
  rw [macroSumSpace_def]
  exact le_iSup_of_le β (le_iSup_of_le hβ le_rfl)

/-- Approximation transfer (`\label{prop:transfer}`, `\label{eq:theta-star}`):
for $d \ge 2$, $N \ge 4$ (so $L = \lceil \log_2 N \rceil \ge 2$), $\ell_0 \ge 1$, and $q \ge 1$,
every $f \in \mathcal{T}(N, d)$ admits $F \in V$ with
$\|f - F \circ \pi\|_{L^\infty(\mathbb{T}^d)} \le
(L + 1)^d \frac{2\pi d \cdot 6^d}{\ell_0} \|f\|_\infty$. -/
theorem exists_mem_macroSumSpace_norm_sub_le {d ℓ₀ N q : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ₀)
    (hN : 4 ≤ N) (hq : 1 ≤ q) {f : C(Torus d, ℂ)} (hf : f ∈ hcTrigPolySpace N d) :
    ∃ F ∈ macroSumSpace (d := d) ℓ₀ (Nat.clog 2 N) q hℓ, ∀ x : Torus d,
      ‖f x - F (gridProj hℓ x)‖ ≤
        ((Nat.clog 2 N + 1 : ℕ) : ℝ) ^ d *
          (2 * Real.pi * (d : ℝ) * (6 : ℝ) ^ d / (ℓ₀ : ℝ)) * ‖f‖ := by
  classical
  set L := Nat.clog 2 N
  have hL : 2 ≤ L := two_le_clog_of_four_le hN
  set act := (activeSimplex d L).filter fun n ↦ dyadicPsi n f ≠ 0
  have hf_sum : f = ∑ n ∈ act, dyadicPsi n f := by
    have h := sum_activeSimplex_dyadicPsi_eq (by omega : 1 ≤ d) hf
    conv_lhs => rw [h]
    symm
    exact Finset.sum_filter_of_ne fun n _ hne ↦ hne
  have hact_le : act.card ≤ (L + 1) ^ d := by
    calc act.card ≤ (activeSimplex d L).card := Finset.card_filter_le _ _
      _ ≤ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (L + 1)).card :=
          Finset.card_le_card (by rw [activeSimplex_def]; exact Finset.filter_subset _ _)
      _ = (L + 1) ^ d := by simp [Fintype.card_piFinset]
  choose β hβ_mem hβ_le using fun n (hn : n ∈ act) ↦
    exists_retainedMacroIndex_ge hd hL hq (Finset.mem_union_left _ (Finset.mem_filter.mp hn).1)
  choose rep hrep using fun n : Fin d → ℕ ↦
    fun j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1)) ↦ dyadicBox_nonempty j
  let g : (n : Fin d → ℕ) → DyadicGrid d ℓ₀ L → ℂ := fun n q' ↦
    if hn : n ∈ activeSimplex d L then
      dyadicPsi n f (rep n (coarsenIndex (fun i ↦ (mem_activeSimplex.mp hn).1 i) q'))
    else 0
  let F : DyadicGrid d ℓ₀ L → ℂ := ∑ n ∈ act, g n
  have hg_mem : ∀ n (hn : n ∈ act), g n ∈ macroSumSpace ℓ₀ L q hℓ := fun n hn ↦ by
    have hn_act : n ∈ activeSimplex d L := (Finset.mem_filter.mp hn).1
    have hn_le : ∀ i, n i ≤ L := (mem_activeSimplex.mp hn_act).1
    have hg_eq : g n = fun q' ↦ dyadicPsi n f (rep n (coarsenIndex hn_le q')) := by
      ext q'; simp [g, hn_act]
    have hmem_part : g n ∈ partitionSpace (dyadicPartition ℓ₀ L hn_le) := by
      rw [mem_partitionSpace_dyadicPartition_iff]
      intro q₁ q₂ hco
      rw [hg_eq]
      dsimp only
      rw [hco]
    exact partitionSpace_macroPartition_le_macroSumSpace hℓ (hβ_mem n hn)
      (partitionSpace_dyadicPartition_le_macroPartition hℓ (hβ_le n hn) hmem_part)
  have hF_mem : F ∈ macroSumSpace ℓ₀ L q hℓ :=
    Submodule.sum_mem _ fun n hn ↦ hg_mem n hn
  refine ⟨F, hF_mem, fun x ↦ ?_⟩
  have hdiff : f x - F (gridProj hℓ x) =
      ∑ n ∈ act, (dyadicPsi n f x - g n (gridProj hℓ x)) := by
    conv_lhs => rw [hf_sum]
    simp only [F, ContinuousMap.coe_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ act, ‖dyadicPsi n f x - g n (gridProj hℓ x)‖ ≤
      (2 * Real.pi * (d : ℝ) * (6 : ℝ) ^ d / (ℓ₀ : ℝ)) * ‖f‖ := fun n hn ↦ by
    have hn_act : n ∈ activeSimplex d L := (Finset.mem_filter.mp hn).1
    have hn_le : ∀ i, n i ≤ L := (mem_activeSimplex.mp hn_act).1
    have hgx : g n (gridProj hℓ x) = dyadicPsi n f (rep n (dyadicIndex ℓ₀ hℓ n x)) := by
      simp only [g, hn_act, ↓reduceDIte, coarsenIndex_gridProj]
    rw [hgx]
    have hidx : dyadicIndex ℓ₀ hℓ n x =
        dyadicIndex ℓ₀ hℓ n (rep n (dyadicIndex ℓ₀ hℓ n x)) :=
      ((mem_dyadicBox_iff_dyadicIndex_eq hℓ).mp (hrep n (dyadicIndex ℓ₀ hℓ n x))).symm
    exact norm_dyadicPsi_sub_le_of_same_box hℓ n hidx f
  rw [hdiff]
  calc ‖∑ n ∈ act, (dyadicPsi n f x - g n (gridProj hℓ x))‖
      ≤ ∑ n ∈ act, ‖dyadicPsi n f x - g n (gridProj hℓ x)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ act, (2 * Real.pi * (d : ℝ) * (6 : ℝ) ^ d / (ℓ₀ : ℝ)) * ‖f‖ :=
        Finset.sum_le_sum hterm
    _ = ((act.card : ℝ) * (2 * Real.pi * (d : ℝ) * (6 : ℝ) ^ d / (ℓ₀ : ℝ))) * ‖f‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (((L + 1 : ℕ) : ℝ) ^ d *
          (2 * Real.pi * (d : ℝ) * (6 : ℝ) ^ d / (ℓ₀ : ℝ))) * ‖f‖ := by
        gcongr
        exact_mod_cast hact_le
    _ = ((L + 1 : ℕ) : ℝ) ^ d *
          (2 * Real.pi * (d : ℝ) * (6 : ℝ) ^ d / (ℓ₀ : ℝ)) * ‖f‖ := rfl

private noncomputable def macroIndexEquiv (d L q : ℕ) :
    ↥(retainedMacroIndices d L q) ≃ Fin (retainedMacroIndices d L q).card := by
  classical
  exact (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))

private noncomputable def macroIndexPad {d L q : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) (hq : 1 ≤ q)
    (j : Fin (d * q ^ (d - 1))) : Fin d → Fin q :=
  if hj : j.val < (retainedMacroIndices d L q).card then
    ((macroIndexEquiv d L q).symm ⟨j.val, hj⟩).1
  else (retainedMacroIndices_nonempty hd hL hq).choose

private lemma macroIndexPad_mem {d L q : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) (hq : 1 ≤ q)
    (j : Fin (d * q ^ (d - 1))) :
    macroIndexPad hd hL hq j ∈ retainedMacroIndices d L q := by
  dsimp only [macroIndexPad]
  split_ifs with hj
  · exact ((macroIndexEquiv d L q).symm ⟨j.val, hj⟩).2
  · exact (retainedMacroIndices_nonempty hd hL hq).choose_spec

private lemma exists_macroIndexPad_eq {d L q : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) (hq : 1 ≤ q)
    {β : Fin d → Fin q} (hβ : β ∈ retainedMacroIndices d L q) :
    ∃ j : Fin (d * q ^ (d - 1)), macroIndexPad hd hL hq j = β := by
  let e := macroIndexEquiv d L q
  have hj_lt : (e ⟨β, hβ⟩).val < d * q ^ (d - 1) :=
    (e ⟨β, hβ⟩).isLt.trans_le (@card_retainedMacroIndices_le d L q (by omega) hq)
  refine ⟨⟨(e ⟨β, hβ⟩).val, hj_lt⟩, ?_⟩
  dsimp only [macroIndexPad]
  split_ifs
  · have h1 : (⟨(e ⟨β, hβ⟩).val, (e ⟨β, hβ⟩).isLt⟩ : Fin (retainedMacroIndices d L q).card) =
        e ⟨β, hβ⟩ := Fin.ext rfl
    change ((e.symm ⟨(e ⟨β, hβ⟩).val, (e ⟨β, hβ⟩).isLt⟩).1 : Fin d → Fin q) = β
    rw [h1, e.symm_apply_apply]
  · exact absurd (e ⟨β, hβ⟩).isLt ‹_›

/-- Padded $K$-tuple ($K = d q^{d - 1}$) of macro-partitions for applying
`abstract_random_norming_iid` (Section 8.3). -/
def macroPartitionTuple {d ℓ₀ L q : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ₀) (hL : 2 ≤ L) (hq : 1 ≤ q) :
    Fin (d * q ^ (d - 1)) → RegularPartition (DyadicGrid d ℓ₀ L) :=
  fun j ↦ macroPartition ℓ₀ L q hℓ (macroIndexPad hd hL hq j)

theorem sumPartitionSpace_macroPartitionTuple {d ℓ₀ L q : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ₀)
    (hL : 2 ≤ L) (hq : 1 ≤ q) :
    sumPartitionSpace (macroPartitionTuple (ℓ₀ := ℓ₀) hd hℓ hL hq) =
      macroSumSpace ℓ₀ L q hℓ := by
  apply le_antisymm
  · rw [sumPartitionSpace_def]
    exact iSup_le fun j ↦
      partitionSpace_macroPartition_le_macroSumSpace hℓ (macroIndexPad_mem hd hL hq j)
  · rw [macroSumSpace_def]
    refine iSup₂_le fun β hβ ↦ ?_
    obtain ⟨j, rfl⟩ := exists_macroIndexPad_eq hd hL hq hβ
    exact partitionSpace_le_sumPartitionSpace (macroPartitionTuple hd hℓ hL hq) j

theorem condExpOp_macroPartitionTuple_comm {d ℓ₀ L q : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ₀)
    (hL : 2 ≤ L) (hq : 1 ≤ q) (i j : Fin (d * q ^ (d - 1))) :
    condExpOp (macroPartitionTuple (ℓ₀ := ℓ₀) hd hℓ hL hq i) ∘ₗ
        condExpOp (macroPartitionTuple (ℓ₀ := ℓ₀) hd hℓ hL hq j) =
      condExpOp (macroPartitionTuple (ℓ₀ := ℓ₀) hd hℓ hL hq j) ∘ₗ
        condExpOp (macroPartitionTuple (ℓ₀ := ℓ₀) hd hℓ hL hq i) :=
  condExpOp_macroPartition_comm hℓ _ _

theorem two_le_maxPartitionCard_macroPartitionTuple {d ℓ₀ L q : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ₀)
    (hL : 2 ≤ L) (hq : 1 ≤ q) :
    2 ≤ maxPartitionCard (macroPartitionTuple (ℓ₀ := ℓ₀) hd hℓ hL hq) := by
  have hK : 0 < d * q ^ (d - 1) := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  let j0 : Fin (d * q ^ (d - 1)) := ⟨0, hK⟩
  have h4 : 4 ≤ (macroPartitionTuple (ℓ₀ := ℓ₀) hd hℓ hL hq j0).cells.card := by
    rw [macroPartitionTuple, card_cells_macroPartition]
    have hpow2 : 4 ≤ (2 * ℓ₀) ^ d := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
        _ ≤ (2 * ℓ₀) ^ d := Nat.pow_le_pow_left (by nlinarith) d
    calc 4 ≤ (2 * ℓ₀) ^ d * 1 := by omega
      _ ≤ (2 * ℓ₀) ^ d * 2 ^ (∑ i : Fin d, macroUpperEnvelope L q (macroIndexPad hd hL hq j0) i) :=
          Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  exact (by omega : 2 ≤ 4).trans
    (h4.trans (card_cells_le_maxPartitionCard (macroPartitionTuple hd hℓ hL hq) j0))

theorem maxPartitionCard_macroPartitionTuple_le {d ℓ₀ N q : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ₀)
    (hN : 4 ≤ N) (hq : 1 ≤ q) :
    (maxPartitionCard (macroPartitionTuple (ℓ₀ := ℓ₀) hd hℓ
      (two_le_clog_of_four_le hN) hq) : ℝ) ≤
      (2 : ℝ) ^ (4 * d + 1) * (ℓ₀ : ℝ) ^ d * (N : ℝ) ^ (1 + (d : ℝ) / (q : ℝ)) := by
  set hL := two_le_clog_of_four_le hN
  rw [maxPartitionCard_def]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨0, Nat.mul_pos (by omega) (pow_pos (by omega) _)⟩, Finset.mem_univ _⟩
    fun j : Fin (d * q ^ (d - 1)) ↦ (macroPartitionTuple (ℓ₀ := ℓ₀) hd hℓ hL hq j).cells.card
  rw [hj₀]
  exact card_cells_macroPartition_le_rpow hℓ (by omega) hq (macroIndexPad_mem hd hL hq j₀)

end TransferApproximation

end

end

end Papers.arxiv_2610_07679

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21523.ComplexityDefs
public import PaperLib.Computability.Complexity.ThreePartition.Defs

import Papers.arxiv_2609_21523.ApproxFrontier
import Papers.arxiv_2609_21523.ComplexityNP
import Papers.arxiv_2609_21523.ExactFrontier
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.ThreePartition.PolyTime
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Strong NP-Completeness (Corollary 2.5) and Approximate Strong NP-Hardness (Corollary 2.9)

Formalizes the polynomial-time reductions from strongly $\mathrm{NP}$-complete 3-Partition
(`threePartitionLanguage`) completing Corollary 2.5 (`cor:nphard`) and Corollary 2.9
(`cor:approxhard`) of Katende (arXiv:2609.21523v2):

- `threePartitionToFrontier`: reduces 3-Partition instances to disjoint-coordinate linear task
  families with trivial common core (`IsDisjointCoord`, `commonCore = ⊥`).
- `disjointCoordTaskFrontierLanguage_isStronglyNPComplete` and
  `exactTaskFrontierLanguage_isStronglyNPComplete`: Corollary 2.5 (`cor:nphard`).
- `approxTaskFrontierLanguage_isStronglyNPHard`: Corollary 2.9 (`cor:approxhard`) for any fixed
  tolerance $\varepsilon > 0$ (and $\varepsilon \ge 0$), using integer scaling
  $\lambda = (\lceil \varepsilon \rceil + 1) \cdot 3 \max\{1, J\}$.

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Corollary 2.5 (`cor:nphard`,
  L225–235) and Corollary 2.9 (`cor:approxhard`, L315–330).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Module Computability

/-! ### Section 1: Scaled Disjoint-Coordinate Reduction Instances -/

section ReductionDefs

/-- Scaled negative witness (`2` tasks on $\mathbb{R}^2$, $K = 1$, $B = 1$) agreeing with
`noWitnessTaskFrontier` at `lam = 1`. -/
@[expose] def scaledNoWitness (lam : ℕ) : LinearTaskFrontierInstance :=
  ⟨2, 1, 1, [1, 1], [(lam : ℤ), 0, 0, (lam : ℤ)]⟩

lemma scaledNoWitness_def (lam : ℕ) :
    scaledNoWitness lam = ⟨2, 1, 1, [1, 1], [(lam : ℤ), 0, 0, (lam : ℤ)]⟩ := by
  rfl

/-- Scaled positive witness (`2` tasks on $\mathbb{R}^2$, $K = 2$, $B = 1$) agreeing with
`yesWitnessTaskFrontier` at `lam = 1`. -/
@[expose] def scaledYesWitness (lam : ℕ) : LinearTaskFrontierInstance :=
  ⟨2, 2, 1, [1, 1], [(lam : ℤ), 0, 0, (lam : ℤ)]⟩

lemma scaledYesWitness_def (lam : ℕ) :
    scaledYesWitness lam = ⟨2, 2, 1, [1, 1], [(lam : ℤ), 0, 0, (lam : ℤ)]⟩ := by
  rfl

/-- Core 3-Partition gadget with `n = P.items.sum` ambient coordinates, `K = P.numTriples` advice
symbols, `B = P.bound` threshold, row block dimensions `P.items`, and operator matrix
$\lambda I_n$. -/
@[expose] def coreTaskFrontier (lam : ℕ) (P : ThreePartitionInstance) :
    LinearTaskFrontierInstance :=
  let n := P.items.sum
  ⟨n, P.numTriples, P.bound, P.items,
    (List.range (n * n)).map fun idx ↦ if idx / n = idx % n then (lam : ℤ) else 0⟩

lemma coreTaskFrontier_def (lam : ℕ) (P : ThreePartitionInstance) :
    coreTaskFrontier lam P =
      let n := P.items.sum
      ⟨n, P.numTriples, P.bound, P.items,
        (List.range (n * n)).map fun idx ↦ if idx / n = idx % n then (lam : ℤ) else 0⟩ := by
  rfl

/-- Scaled reduction from a 3-Partition instance `P` to a linear task-frontier instance with
integer matrix multiplier `lam`. -/
def scaledThreePartitionToFrontier (lam : ℕ) (P : ThreePartitionInstance) :
    LinearTaskFrontierInstance :=
  if P.IsWellFormed then
    if P.numTriples = 0 then scaledYesWitness lam else coreTaskFrontier lam P
  else scaledNoWitness lam

lemma scaledThreePartitionToFrontier_def (lam : ℕ) (P : ThreePartitionInstance) :
    scaledThreePartitionToFrontier lam P =
      if P.IsWellFormed then
        if P.numTriples = 0 then scaledYesWitness lam else coreTaskFrontier lam P
      else scaledNoWitness lam := by
  rfl

/-- Unscaled (`lam = 1`) reduction from `ThreePartitionInstance` to disjoint-coordinate
`LinearTaskFrontierInstance` for Corollary 2.5 (`cor:nphard`). -/
def threePartitionToFrontier (P : ThreePartitionInstance) : LinearTaskFrontierInstance :=
  scaledThreePartitionToFrontier 1 P

lemma threePartitionToFrontier_def (P : ThreePartitionInstance) :
    threePartitionToFrontier P = scaledThreePartitionToFrontier 1 P := by
  rfl

/-- Integer scaling factor $\lambda = (\lceil \varepsilon \rceil + 1) \cdot 3 \max\{1, J\}$ used
in Corollary 2.9 (`cor:approxhard`). -/
noncomputable def approxScaleFactor (ε : ℝ) (P : ThreePartitionInstance) : ℕ :=
  (Nat.ceil ε + 1) * (3 * max 1 P.numTriples)

lemma approxScaleFactor_def (ε : ℝ) (P : ThreePartitionInstance) :
    approxScaleFactor ε P = (Nat.ceil ε + 1) * (3 * max 1 P.numTriples) := by
  rfl

lemma one_le_approxScaleFactor (ε : ℝ) (P : ThreePartitionInstance) :
    1 ≤ approxScaleFactor ε P := by
  rw [approxScaleFactor_def]
  exact Nat.mul_pos (by omega) (by omega)

lemma scaledNoWitness_isWellFormed (lam : ℕ) : (scaledNoWitness lam).IsWellFormed := by
  rw [scaledNoWitness_def, LinearTaskFrontierInstance.isWellFormed_iff]
  simp

lemma scaledYesWitness_isWellFormed (lam : ℕ) : (scaledYesWitness lam).IsWellFormed := by
  rw [scaledYesWitness_def, LinearTaskFrontierInstance.isWellFormed_iff]
  simp

lemma coreTaskFrontier_isWellFormed (lam : ℕ) {P : ThreePartitionInstance}
    (hW : P.IsWellFormed) (hm : 1 ≤ P.numTriples) : (coreTaskFrontier lam P).IsWellFormed := by
  rw [coreTaskFrontier_def, LinearTaskFrontierInstance.isWellFormed_iff]
  rw [ThreePartitionInstance.isWellFormed_iff] at hW
  dsimp only
  refine ⟨by rw [hW.1]; omega, hm, ?_⟩
  simp

theorem scaledThreePartitionToFrontier_isWellFormed (lam : ℕ) (P : ThreePartitionInstance) :
    (scaledThreePartitionToFrontier lam P).IsWellFormed := by
  rw [scaledThreePartitionToFrontier_def]
  split_ifs with hW hm
  · exact scaledYesWitness_isWellFormed lam
  · exact coreTaskFrontier_isWellFormed lam hW (Nat.pos_of_ne_zero hm)
  · exact scaledNoWitness_isWellFormed lam

private lemma scaledYesWitness_one_isDisjointCoord : (scaledYesWitness 1).IsDisjointCoord := by
  rw [LinearTaskFrontierInstance.isDisjointCoord_def]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro r hr
    change r < 2 at hr
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> decide
  · intro j hj
    change j < 2 at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide

private lemma scaledNoWitness_one_isDisjointCoord : (scaledNoWitness 1).IsDisjointCoord := by
  rw [LinearTaskFrontierInstance.isDisjointCoord_def]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro r hr
    change r < 2 at hr
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> decide
  · intro j hj
    change j < 2 at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide

private lemma coreTaskFrontier_entries_getD (lam : ℕ) (P : ThreePartitionInstance)
    {r j : ℕ} (hr : r < P.items.sum) (hj : j < P.items.sum) :
    (coreTaskFrontier lam P).entries.getD (r * P.items.sum + j) 0 =
      if r = j then (lam : ℤ) else 0 := by
  let n := P.items.sum
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  have hidx : r * n + j < n * n := by
    calc r * n + j < r * n + n := Nat.add_lt_add_left hj _
      _ = (r + 1) * n := by rw [Nat.succ_mul]
      _ ≤ n * n := Nat.mul_le_mul_right _ hr
  have hdiv : (r * n + j) / n = r := by
    rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, add_zero]
  have hmod : (r * n + j) % n = j := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [coreTaskFrontier_def]
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx, Option.map_some,
    Option.getD_some, hdiv, hmod]

lemma coreTaskFrontier_isDisjointCoord_one {P : ThreePartitionInstance}
    (hW : P.IsWellFormed) (hm : 1 ≤ P.numTriples) :
    (coreTaskFrontier 1 P).IsDisjointCoord := by
  have hW' := hW
  rw [ThreePartitionInstance.isWellFormed_iff] at hW'
  rw [LinearTaskFrontierInstance.isDisjointCoord_def]
  refine ⟨by change 2 ≤ P.items.length; rw [hW'.1]; omega, ?_, ?_, ?_⟩
  · intro z hz
    rw [coreTaskFrontier_def] at hz
    dsimp only at hz
    rcases List.mem_map.mp hz with ⟨idx, _, rfl⟩
    split_ifs <;> simp
  · intro r hr
    change r < P.items.sum at hr
    change (∑ j : Fin P.items.sum,
      if (coreTaskFrontier 1 P).entries.getD (r * P.items.sum + j.1) 0 = 1 then 1 else 0) = 1
    rw [Finset.sum_eq_single ⟨r, hr⟩]
    · rw [coreTaskFrontier_entries_getD 1 P hr hr]
      simp
    · intro j _ hjne
      have hrj : r ≠ j.1 := fun h ↦ hjne (Fin.ext h.symm)
      rw [coreTaskFrontier_entries_getD 1 P hr j.2]
      simp [hrj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro j hj
    change j < P.items.sum at hj
    change (∑ r ∈ Finset.range P.items.sum,
      if (coreTaskFrontier 1 P).entries.getD (r * P.items.sum + j) 0 = 1 then 1 else 0) ≤ 1
    rw [Finset.sum_eq_single j]
    · rw [coreTaskFrontier_entries_getD 1 P hj hj]
      simp
    · intro r hr hrj
      rw [coreTaskFrontier_entries_getD 1 P (Finset.mem_range.mp hr) hj]
      simp [hrj]
    · intro hmem; exact absurd (Finset.mem_range.mpr hj) hmem

theorem threePartitionToFrontier_isDisjointCoord (P : ThreePartitionInstance) :
    (threePartitionToFrontier P).IsDisjointCoord := by
  rw [threePartitionToFrontier_def, scaledThreePartitionToFrontier_def]
  split_ifs with hW hm
  · exact scaledYesWitness_one_isDisjointCoord
  · exact coreTaskFrontier_isDisjointCoord_one hW (Nat.pos_of_ne_zero hm)
  · exact scaledNoWitness_one_isDisjointCoord

end ReductionDefs

/-! ### Section 2: Stacked Rank, Exact/Approximate Frontiers, and Spectral Bounds -/

section SpectralAndRank

private lemma singularValue_ge_of_norm_eq {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] F) (S₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {c : ℝ} {p : ℕ} (hp : p < Module.finrank ℝ S₁) (hnorm : ∀ x ∈ S₁, ‖A x‖ = c * ‖x‖) :
    c ≤ A.singularValues p := by
  let m := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let tailSet : Finset (Fin m) := Finset.univ.filter fun i ↦ p ≤ (i : ℕ)
  let S₂ := A.rightSingularBasis.spanIndices (tailSet : Set (Fin m))
  have hm_eq : m = n := finrank_euclideanSpace_fin
  have hS2_dim : n ≤ Module.finrank ℝ S₂ + p := by
    rw [A.rightSingularBasis.finrank_spanIndices]
    let headSet : Finset (Fin m) := Finset.univ.filter fun i ↦ (i : ℕ) < p
    have hhead_le : headSet.card ≤ p := by
      have himg : headSet.image Fin.val ⊆ Finset.range p := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      calc headSet.card = (headSet.image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range p).card := Finset.card_le_card himg
        _ = p := Finset.card_range p
    have hunion : headSet ∪ tailSet = Finset.univ := by
      ext i
      simp only [headSet, tailSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Nat.lt_or_ge (i : ℕ) p)
    have hcard_le := Finset.card_union_le headSet tailSet
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard_le
    omega
  have hinf_pos : 0 < Module.finrank ℝ (↥(S₁ ⊓ S₂)) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
    have hsup : Module.finrank ℝ (↥(S₁ ⊔ S₂)) ≤ n :=
      (Submodule.finrank_le (S₁ ⊔ S₂)).trans_eq hm_eq
    omega
  have hnt : Nontrivial ↥(S₁ ⊓ S₂) := Module.nontrivial_of_finrank_pos hinf_pos
  obtain ⟨⟨x, hx_mem⟩, hx_ne⟩ := exists_ne (0 : ↥(S₁ ⊓ S₂))
  have hx0 : x ≠ 0 := fun h ↦ hx_ne (Subtype.ext h)
  have htail_eq : (tailSet : Set (Fin m)) = {i : Fin m | p ≤ (i : ℕ)} := by
    ext i
    simp [tailSet]
  have hx2 : x ∈ A.rightSingularBasis.spanIndices {i | p ≤ (i : ℕ)} :=
    htail_eq ▸ hx_mem.2
  have hle_sv := A.norm_apply_le_singularValues_mul_norm hx2
  rw [hnorm x hx_mem.1] at hle_sv
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  nlinarith

private lemma coreTaskFrontier_toLinearMaps_apply (lam : ℕ) (P : ThreePartitionInstance)
    (u : Fin (coreTaskFrontier lam P).rowDims.length)
    (x : EuclideanSpace ℝ (Fin (coreTaskFrontier lam P).ambientDim))
    (i : Fin ((coreTaskFrontier lam P).rowDimAt u)) :
    ((coreTaskFrontier lam P).toLinearMaps u x) i =
      (lam : ℝ) * x ⟨(coreTaskFrontier lam P).rowOffset u.1 + i.1,
        (coreTaskFrontier lam P).rowOffset_add_lt u i⟩ := by
  let I := coreTaskFrontier lam P
  let r := I.rowOffset u.1 + i.1
  have hrI : r < I.ambientDim := I.rowOffset_add_lt u i
  have hr : r < P.items.sum := hrI
  rw [LinearTaskFrontierInstance.toLinearMaps_def]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    WithLp.ofLp_toLp]
  rw [Finset.sum_eq_single ⟨r, hrI⟩]
  · rw [LinearTaskFrontierInstance.taskMatrix_apply]
    change ((coreTaskFrontier lam P).entries.getD (r * P.items.sum + r) 0 : ℝ) * x ⟨r, hrI⟩ = _
    rw [coreTaskFrontier_entries_getD lam P hr hr]
    simp only [↓reduceIte, Int.cast_natCast]
    rfl
  · intro j _ hjne
    have hrj : r ≠ j.1 := fun h ↦ hjne (Fin.ext h.symm)
    rw [LinearTaskFrontierInstance.taskMatrix_apply]
    change ((coreTaskFrontier lam P).entries.getD (r * P.items.sum + j.1) 0 : ℝ) * x j = 0
    rw [coreTaskFrontier_entries_getD lam P hr j.2]
    simp [hrj]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private def coreRowBlock (lam : ℕ) (P : ThreePartitionInstance)
    (u : Fin (coreTaskFrontier lam P).rowDims.length) :
    Finset (Fin (coreTaskFrontier lam P).ambientDim) :=
  let I := coreTaskFrontier lam P
  (Finset.univ : Finset (Fin (I.rowDimAt u))).image fun i ↦
    ⟨I.rowOffset u.1 + i.1, I.rowOffset_add_lt u i⟩

private def coreCoordFinset (lam : ℕ) (P : ThreePartitionInstance)
    (C : Finset (Fin (coreTaskFrontier lam P).rowDims.length)) :
    Finset (Fin (coreTaskFrontier lam P).ambientDim) :=
  C.biUnion (coreRowBlock lam P)

private lemma card_coreCoordFinset (lam : ℕ) (P : ThreePartitionInstance)
    (C : Finset (Fin (coreTaskFrontier lam P).rowDims.length)) :
    (coreCoordFinset lam P C).card = ∑ u ∈ C, (coreTaskFrontier lam P).rowDims[u.1] := by
  let I := coreTaskFrontier lam P
  rw [coreCoordFinset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [coreRowBlock, Finset.card_image_of_injective]
    · simp only [Finset.card_univ, Fintype.card_fin]
      exact LinearTaskFrontierInstance.rowDimAt_def I u
    · intro a b hab
      have hval : I.rowOffset u.1 + a.1 = I.rowOffset u.1 + b.1 := congrArg Fin.val hab
      exact Fin.ext (by omega)
  · intro u _ v _ huv
    change Disjoint (coreRowBlock lam P u) (coreRowBlock lam P v)
    rw [Finset.disjoint_left]
    intro j hju hjv
    rw [coreRowBlock, Finset.mem_image] at hju hjv
    rcases hju with ⟨i₁, _, h₁⟩
    rcases hjv with ⟨i₂, _, h₂⟩
    have heq : I.rowOffset u.1 + i₁.1 = I.rowOffset v.1 + i₂.1 :=
      congrArg Fin.val (h₁.trans h₂.symm)
    exact huv (I.rowOffset_add_inj heq).1

private lemma norm_sq_coreTaskFrontier (lam : ℕ) (P : ThreePartitionInstance)
    (C : Finset (Fin (coreTaskFrontier lam P).rowDims.length))
    (x : EuclideanSpace ℝ (Fin (coreTaskFrontier lam P).ambientDim)) :
    ‖stackedOp (coreTaskFrontier lam P).toLinearMaps C x‖ ^ 2 =
      (lam : ℝ) ^ 2 * ∑ j ∈ coreCoordFinset lam P C, (x j) ^ 2 := by
  let I := coreTaskFrontier lam P
  rw [norm_sq_stackedOp]
  calc ∑ u ∈ C, ‖I.toLinearMaps u x‖ ^ 2
      = ∑ u ∈ C, ∑ i : Fin (I.rowDimAt u),
          ((lam : ℝ) * x ⟨I.rowOffset u.1 + i.1, I.rowOffset_add_lt u i⟩) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coreTaskFrontier_toLinearMaps_apply lam P u x i, Real.norm_eq_abs, sq_abs]
    _ = ∑ u ∈ C, (lam : ℝ) ^ 2 *
          ∑ i : Fin (I.rowDimAt u), (x ⟨I.rowOffset u.1 + i.1, I.rowOffset_add_lt u i⟩) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = (lam : ℝ) ^ 2 * ∑ u ∈ C, ∑ j ∈ coreRowBlock lam P u, (x j) ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        symm
        rw [coreRowBlock, Finset.sum_image]
        intro a _ b _ hab
        have hval : I.rowOffset u.1 + a.1 = I.rowOffset u.1 + b.1 := congrArg Fin.val hab
        exact Fin.ext (by omega)
    _ = (lam : ℝ) ^ 2 * ∑ j ∈ coreCoordFinset lam P C, (x j) ^ 2 := by
        congr 1
        rw [coreCoordFinset, Finset.sum_biUnion]
        intro u _ v _ huv
        change Disjoint (coreRowBlock lam P u) (coreRowBlock lam P v)
        rw [Finset.disjoint_left]
        intro j hju hjv
        rw [coreRowBlock, Finset.mem_image] at hju hjv
        rcases hju with ⟨i₁, _, h₁⟩
        rcases hjv with ⟨i₂, _, h₂⟩
        have heq : I.rowOffset u.1 + i₁.1 = I.rowOffset v.1 + i₂.1 :=
          congrArg Fin.val (h₁.trans h₂.symm)
        exact huv (I.rowOffset_add_inj heq).1

private lemma coreTaskFrontier_stackedRank (lam : ℕ) (hlam : 1 ≤ lam)
    (P : ThreePartitionInstance) (C : Finset (Fin (coreTaskFrontier lam P).rowDims.length)) :
    stackedRank (coreTaskFrontier lam P).toLinearMaps C =
      ∑ u ∈ C, (coreTaskFrontier lam P).rowDims[u.1] := by
  let I := coreTaskFrontier lam P
  let b := EuclideanSpace.basisFun (Fin I.ambientDim) ℝ
  let S := b.spanIndices (coreCoordFinset lam P C : Set (Fin I.ambientDim))
  have hker_eq : LinearMap.ker (stackedOp I.toLinearMaps C) =
      b.spanIndices ((coreCoordFinset lam P C : Set (Fin I.ambientDim))ᶜ) := by
    ext x
    rw [LinearMap.mem_ker, b.mem_spanIndices_iff]
    have hlam_sq : (lam : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (by omega : lam ≠ 0))
    have hnorm_iff : stackedOp I.toLinearMaps C x = 0 ↔
        ∑ j ∈ coreCoordFinset lam P C, (x j) ^ 2 = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_coreTaskFrontier, mul_eq_zero,
        or_iff_right hlam_sq]
    rw [hnorm_iff, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x j))]
    constructor
    · intro h j hj
      rw [Set.notMem_compl_iff, Finset.mem_coe] at hj
      rw [EuclideanSpace.basisFun_repr]
      exact sq_eq_zero_iff.mp (h j hj)
    · intro h j hj
      have hj' : j ∉ ((coreCoordFinset lam P C : Set (Fin I.ambientDim))ᶜ) := by
        simpa [Set.notMem_compl_iff, Finset.mem_coe] using hj
      have hx := h j hj'
      rw [EuclideanSpace.basisFun_repr] at hx
      simp [hx]
  have hS_orth : Sᗮ = LinearMap.ker (stackedOp I.toLinearMaps C) := by
    rw [hker_eq]
    exact b.orthogonal_spanIndices _
  have hdim1 := LinearMap.finrank_range_add_finrank_ker (stackedOp I.toLinearMaps C)
  have hdim2 := Submodule.finrank_add_finrank_orthogonal S
  rw [hS_orth] at hdim2
  rw [stackedRank_def, taskRank_def]
  have hfin_S : Module.finrank ℝ S = (coreCoordFinset lam P C).card := b.finrank_spanIndices _
  rw [card_coreCoordFinset] at hfin_S
  dsimp only [I] at hfin_S hdim1 hdim2
  change Module.finrank ℝ (LinearMap.range (stackedOp (coreTaskFrontier lam P).toLinearMaps C)) =
    ∑ u ∈ C, (coreTaskFrontier lam P).rowDims[u.1]
  omega

private lemma coreTaskFrontier_exactFrontier_le_iff (lam : ℕ) (hlam : 1 ≤ lam)
    {P : ThreePartitionInstance} (hW : P.IsWellFormed) (hm : 1 ≤ P.numTriples) :
    exactFrontier (coreTaskFrontier lam P).toLinearMaps P.numTriples ≤ P.bound ↔
      P.HasThreePartition := by
  let I := coreTaskFrontier lam P
  have hI_len : I.rowDims.length = P.items.length := rfl
  let eI : Fin I.rowDims.length ≃ Fin P.items.length := Fin.castOrderIso hI_len
  have hW' := hW
  rw [ThreePartitionInstance.isWellFormed_iff] at hW'
  have hB_pos : 1 ≤ P.bound := by
    have hlen : 0 < P.items.length := by rw [hW'.1]; omega
    have ha := hW'.2.1 (P.items[0]'hlen) (List.getElem_mem hlen)
    omega
  have htotal : ∑ u : Fin I.rowDims.length, I.rowDims[u.1] = P.numTriples * P.bound := by
    calc ∑ u : Fin I.rowDims.length, I.rowDims[u.1]
        = I.rowDims.sum := Fin.sum_univ_getElem I.rowDims
      _ = P.items.sum := rfl
      _ = P.numTriples * P.bound := hW'.2.2
  rw [exactFrontier_le_iff_finpartition I.toLinearMaps hm]
  constructor
  · rintro ⟨Part, hcard, hrank⟩
    have hrank' : ∀ C ∈ Part.parts, ∑ u ∈ C, I.rowDims[u.1] ≤ P.bound := fun C hC ↦ by
      have h := hrank C hC
      rwa [coreTaskFrontier_stackedRank lam hlam P C] at h
    have hpart_sum : ∑ C ∈ Part.parts, ∑ u ∈ C, I.rowDims[u.1] = P.numTriples * P.bound := by
      have hbi := Finset.sum_biUnion (s := Part.parts) (t := id)
        (f := fun u : Fin I.rowDims.length ↦ I.rowDims[u.1])
        (fun C₁ hC₁ C₂ hC₂ hne ↦ Part.disjoint hC₁ hC₂ hne)
      simp only [id_eq] at hbi
      rw [Part.biUnion_parts] at hbi
      exact hbi.symm.trans htotal
    have hle_sum : P.numTriples * P.bound ≤ Part.parts.card * P.bound := by
      calc P.numTriples * P.bound
          = ∑ C ∈ Part.parts, ∑ u ∈ C, I.rowDims[u.1] := hpart_sum.symm
        _ ≤ ∑ _C ∈ Part.parts, P.bound := Finset.sum_le_sum hrank'
        _ = Part.parts.card * P.bound := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_eq : Part.parts.card = P.numTriples :=
      le_antisymm hcard (Nat.le_of_mul_le_mul_right hle_sum hB_pos)
    have hsum_eq : ∀ C ∈ Part.parts, ∑ u ∈ C, I.rowDims[u.1] = P.bound := by
      intro C hC
      by_contra hne
      have hlt : ∑ u ∈ C, I.rowDims[u.1] < P.bound := lt_of_le_of_ne (hrank' C hC) hne
      have hstrict : ∑ D ∈ Part.parts, ∑ u ∈ D, I.rowDims[u.1] <
          ∑ _D ∈ Part.parts, P.bound :=
        Finset.sum_lt_sum hrank' ⟨C, hC, hlt⟩
      rw [hpart_sum, Finset.sum_const, smul_eq_mul, hcard_eq] at hstrict
      exact lt_irrefl _ hstrict
    let e : Fin P.numTriples ≃ Part.parts :=
      (Fintype.equivFinOfCardEq (by simp [hcard_eq])).symm
    let A : Fin P.numTriples → Finset (Fin P.items.length) :=
      fun j ↦ (e j).1.map eI.toEmbedding
    rw [ThreePartitionInstance.hasThreePartition_iff_exists_finset_partition]
    refine ⟨A, ?_, ?_, fun j ↦ ?_⟩
    · intro j₁ j₂ hne
      have hene : (e j₁).1 ≠ (e j₂).1 := fun h ↦ hne (e.injective (Subtype.ext h))
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [A, Finset.mem_map, Equiv.coe_toEmbedding] at hu₁ hu₂
      rcases hu₁ with ⟨v₁, hv₁, rfl⟩
      rcases hu₂ with ⟨v₂, hv₂, hv_eq⟩
      have hveq : v₁ = v₂ := eI.injective hv_eq.symm
      exact Finset.disjoint_left.mp (Part.disjoint (e j₁).2 (e j₂).2 hene) hv₁ (hveq ▸ hv₂)
    · ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, A, Finset.mem_map,
        Equiv.coe_toEmbedding]
      obtain ⟨C, hC, huC⟩ := Part.exists_mem (Finset.mem_univ (eI.symm u))
      exact ⟨e.symm ⟨C, hC⟩, eI.symm u, by simpa using huC, eI.apply_symm_apply u⟩
    · have hsj : ∑ i ∈ A j, P.items[i.1] = P.bound := by
        change ∑ i ∈ (e j).1.map eI.toEmbedding, P.items[i.1] = P.bound
        rw [Finset.sum_map]
        have hcongr : ∑ u ∈ (e j).1, P.items[(eI.toEmbedding u).1] =
            ∑ u ∈ (e j).1, I.rowDims[u.1] :=
          Finset.sum_congr rfl fun u _ ↦ rfl
        rw [hcongr]
        exact hsum_eq (e j).1 (e j).2
      exact ⟨hW.card_eq_three_of_sum_eq_bound hm hsj, hsj⟩
  · rw [ThreePartitionInstance.hasThreePartition_iff_exists_finset_partition]
    rintro ⟨A, hdisj, huniv, hcard_sum⟩
    have hex : ∀ i : Fin P.items.length, ∃ j : Fin P.numTriples, i ∈ A j := fun i ↦ by
      have hi : i ∈ Finset.univ.biUnion A := huniv.symm ▸ Finset.mem_univ i
      simpa using hi
    let g : Fin I.rowDims.length → Fin P.numTriples := fun i ↦ Classical.choose (hex (eI i))
    have hg_mem : ∀ i : Fin I.rowDims.length, eI i ∈ A (g i) :=
      fun i ↦ Classical.choose_spec (hex (eI i))
    refine ⟨partitionOfAdvice g, card_partitionOfAdvice_le g, fun C hC ↦ ?_⟩
    obtain ⟨_, j, hj⟩ := (mem_parts_partitionOfAdvice_iff g C).mp hC
    have hfib : C = (A j).map eI.symm.toEmbedding := by
      rw [hj]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      constructor
      · intro h
        exact ⟨eI i, h ▸ hg_mem i, eI.symm_apply_apply i⟩
      · rintro ⟨a, ha, rfl⟩
        by_contra hne
        have hmem := hg_mem (eI.symm a)
        rw [eI.apply_symm_apply] at hmem
        exact Finset.disjoint_left.mp (hdisj hne) hmem ha
    rw [coreTaskFrontier_stackedRank lam hlam P C, hfib, Finset.sum_map]
    have hcongr : ∑ a ∈ A j, I.rowDims[(eI.symm.toEmbedding a).1] = ∑ a ∈ A j, P.items[a.1] :=
      Finset.sum_congr rfl fun a _ ↦ rfl
    rw [hcongr]
    exact (hcard_sum j).2.le

private lemma coreTaskFrontier_singularValue_ge (lam : ℕ) (P : ThreePartitionInstance)
    (C : Finset (Fin (coreTaskFrontier lam P).rowDims.length)) {p : ℕ}
    (hp : p < stackedRank (coreTaskFrontier lam P).toLinearMaps C) :
    (lam : ℝ) ≤ (stackedOp (coreTaskFrontier lam P).toLinearMaps C).singularValues p := by
  let I := coreTaskFrontier lam P
  let A := stackedOp I.toLinearMaps C
  let b := EuclideanSpace.basisFun (Fin I.ambientDim) ℝ
  let S₁ := b.spanIndices (coreCoordFinset lam P C : Set (Fin I.ambientDim))
  have hlam_pos : 1 ≤ lam := by
    by_contra! h0
    have hlam0 : lam = 0 := by omega
    subst hlam0
    have hzero : A = 0 := by
      ext x u i
      rw [stackedOp_apply, coreTaskFrontier_toLinearMaps_apply]
      simp
    have hrk0 : stackedRank (coreTaskFrontier 0 P).toLinearMaps C = 0 := by
      rw [stackedRank_def, taskRank_def]
      change Module.finrank ℝ (LinearMap.range A) = 0
      rw [hzero, LinearMap.range_zero, finrank_bot]
    omega
  have hS1_dim : Module.finrank ℝ S₁ = stackedRank I.toLinearMaps C := by
    rw [b.finrank_spanIndices, card_coreCoordFinset, coreTaskFrontier_stackedRank lam hlam_pos P C]
  have hnorm_eq : ∀ x ∈ S₁, ‖A x‖ = (lam : ℝ) * ‖x‖ := fun x hx1 ↦ by
    have hsq : ‖A x‖ ^ 2 = ((lam : ℝ) * ‖x‖) ^ 2 := by
      rw [norm_sq_coreTaskFrontier lam P C x, mul_pow, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      congr 1
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      rw [b.mem_spanIndices_iff] at hx1
      have hxj : b.repr x j = 0 := hx1 j (by simpa [Finset.mem_coe] using hj)
      rw [EuclideanSpace.basisFun_repr] at hxj
      simp [hxj]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))).mp hsq
  exact singularValue_ge_of_norm_eq A S₁ (hS1_dim.symm ▸ hp) hnorm_eq

theorem approxFrontier_le_exactFrontier {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 ≤ ε) :
    approxFrontier T K ε ≤ exactFrontier T K := by
  rw [approxFrontier_le_iff T hK hε]
  obtain ⟨a, φ, ψ, hφ, hψ, hex⟩ := (hasExactRecovery_def _ _ _).mp (exactFrontier_spec T hK)
  refine (hasApproxRecovery_def T K (exactFrontier T K) ε).mpr
    ⟨hε, a, φ, ψ, hφ, hψ, fun u x ↦ ?_⟩
  rw [hex u x, sub_self, norm_zero]
  exact hε

private lemma scaledYesWitness_approxFrontier_le (lam : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    approxFrontier (scaledYesWitness lam).toLinearMaps 2 ε ≤ 1 := by
  let I := scaledYesWitness lam
  have hamb : I.ambientDim = 2 := rfl
  have hlen : I.rowDims.length = 2 := rfl
  refine (approxFrontier_le_exactFrontier I.toLinearMaps (by decide) hε).trans ?_
  rw [exactFrontier_le_iff _ (by decide), hasExactRecovery_def]
  let φ : Fin 2 → Metric.closedBall (0 : EuclideanSpace ℝ (Fin I.ambientDim)) 1 →
      EuclideanSpace ℝ (Fin 1) :=
    fun j x ↦ WithLp.toLp 2 (fun _ ↦ (lam : ℝ) * x.1 ⟨j.1, by omega⟩)
  let ψ : ∀ u : Fin I.rowDims.length,
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (I.rowDimAt u)) :=
    fun _ z ↦ WithLp.toLp 2 (fun _ ↦ z 0)
  have hφ : ∀ j, Continuous (φ j) := fun j ↦
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin I.ambientDim ↦ ℝ) ⟨j.1, by omega⟩).comp
          continuous_subtype_val))
  have hψ : ∀ u, Continuous (ψ u) := fun u ↦
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (I.rowDimAt u) ↦ ℝ)).comp
      (continuous_pi fun _ ↦ PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  refine ⟨fun u ↦ ⟨u.1, by omega⟩, φ, ψ, hφ, hψ, fun u x ↦ ?_⟩
  ext i
  rcases u with ⟨u, hu⟩
  rcases i with ⟨i, hi⟩
  have hu2 : u < 2 := by omega
  have hi' := hi
  rw [LinearTaskFrontierInstance.rowDimAt_def] at hi'
  have hi0 : i = 0 := by
    have : i < 1 := by rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> exact hi'
    omega
  subst hi0
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
  · change (lam : ℝ) * x.1 ⟨0, by omega⟩ = (I.toLinearMaps ⟨0, hu⟩ x.1) ⟨0, hi⟩
    rw [LinearTaskFrontierInstance.toLinearMaps_def]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, LinearTaskFrontierInstance.taskMatrix_apply]
    symm
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · rw [LinearTaskFrontierInstance.rowOffset_def]
      simp [I, scaledYesWitness]
    · intro j _ hjne
      have hj1 : j.1 = 1 := by
        have hlt : j.1 < 2 := by omega
        have h0 : j.1 ≠ 0 := fun h ↦ hjne (Fin.ext h)
        omega
      rw [LinearTaskFrontierInstance.rowOffset_def]
      simp [I, scaledYesWitness, hj1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · change (lam : ℝ) * x.1 ⟨1, by omega⟩ = (I.toLinearMaps ⟨1, hu⟩ x.1) ⟨0, hi⟩
    rw [LinearTaskFrontierInstance.toLinearMaps_def]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, LinearTaskFrontierInstance.taskMatrix_apply]
    symm
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · rw [LinearTaskFrontierInstance.rowOffset_def]
      simp [I, scaledYesWitness]
    · intro j _ hjne
      have hj0 : j.1 = 0 := by
        have hlt : j.1 < 2 := by omega
        have h1 : j.1 ≠ 1 := fun h ↦ hjne (Fin.ext h)
        omega
      rw [LinearTaskFrontierInstance.rowOffset_def]
      simp [I, scaledYesWitness, hj0]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma scaledNoWitness_one_lt_approxFrontier {lam : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hstrict : Real.sqrt (2 : ℝ) * ε < (lam : ℝ)) :
    1 < approxFrontier (scaledNoWitness lam).toLinearMaps 1 ε := by
  let I := scaledNoWitness lam
  have hamb : I.ambientDim = 2 := rfl
  have hlen : I.rowDims.length = 2 := rfl
  let u₀ : Fin I.rowDims.length := ⟨0, by omega⟩
  let u₁ : Fin I.rowDims.length := ⟨1, by omega⟩
  let j₀ : Fin I.ambientDim := ⟨0, by omega⟩
  let j₁ : Fin I.ambientDim := ⟨1, by omega⟩
  let A_full := stackedOp I.toLinearMaps Finset.univ
  have hnorm_id : ∀ x : EuclideanSpace ℝ (Fin I.ambientDim),
      ‖A_full x‖ = (lam : ℝ) * ‖x‖ := fun x ↦ by
    have hsq : ‖A_full x‖ ^ 2 = ((lam : ℝ) * ‖x‖) ^ 2 := by
      have hdim0 : I.rowDimAt u₀ = 1 := by
        rw [LinearTaskFrontierInstance.rowDimAt_def]; rfl
      have hdim1 : I.rowDimAt u₁ = 1 := by
        rw [LinearTaskFrontierInstance.rowDimAt_def]; rfl
      have eval0 : (I.toLinearMaps u₀ x) ⟨0, by omega⟩ = (lam : ℝ) * x j₀ := by
        rw [LinearTaskFrontierInstance.toLinearMaps_def]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          WithLp.ofLp_toLp, LinearTaskFrontierInstance.taskMatrix_apply]
        rw [Finset.sum_eq_single j₀]
        · rw [LinearTaskFrontierInstance.rowOffset_def]; simp [I, scaledNoWitness, u₀, j₀]
        · intro j _ hjne
          have hj1 : j.1 = 1 := by
            have hlt : j.1 < 2 := by omega
            have h0 : j.1 ≠ 0 := fun h ↦ hjne (Fin.ext h)
            omega
          rw [LinearTaskFrontierInstance.rowOffset_def]; simp [I, scaledNoWitness, u₀, hj1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have eval1 : (I.toLinearMaps u₁ x) ⟨0, by omega⟩ = (lam : ℝ) * x j₁ := by
        rw [LinearTaskFrontierInstance.toLinearMaps_def]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          WithLp.ofLp_toLp, LinearTaskFrontierInstance.taskMatrix_apply]
        rw [Finset.sum_eq_single j₁]
        · rw [LinearTaskFrontierInstance.rowOffset_def]; simp [I, scaledNoWitness, u₁, j₁]
        · intro j _ hjne
          have hj0 : j.1 = 0 := by
            have hlt : j.1 < 2 := by omega
            have h1 : j.1 ≠ 1 := fun h ↦ hjne (Fin.ext h)
            omega
          rw [LinearTaskFrontierInstance.rowOffset_def]; simp [I, scaledNoWitness, u₁, hj0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hu0 : ‖I.toLinearMaps u₀ x‖ ^ 2 = ((lam : ℝ) * x j₀) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hsum : (∑ i : Fin (I.rowDimAt u₀), ‖(I.toLinearMaps u₀ x) i‖ ^ 2) =
            ‖(I.toLinearMaps u₀ x) ⟨0, by omega⟩‖ ^ 2 := by
          refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin (I.rowDimAt u₀)) (fun i _ hi ↦ ?_)
            (fun hm ↦ absurd (Finset.mem_univ _) hm)
          have hi_lt : i.1 < 1 := by simpa [hdim0] using i.2
          exact absurd (Fin.ext (by omega : i.1 = 0)) hi
        rw [hsum, eval0, Real.norm_eq_abs, sq_abs]
      have hu1 : ‖I.toLinearMaps u₁ x‖ ^ 2 = ((lam : ℝ) * x j₁) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hsum : (∑ i : Fin (I.rowDimAt u₁), ‖(I.toLinearMaps u₁ x) i‖ ^ 2) =
            ‖(I.toLinearMaps u₁ x) ⟨0, by omega⟩‖ ^ 2 := by
          refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin (I.rowDimAt u₁)) (fun i _ hi ↦ ?_)
            (fun hm ↦ absurd (Finset.mem_univ _) hm)
          have hi_lt : i.1 < 1 := by simpa [hdim1] using i.2
          exact absurd (Fin.ext (by omega : i.1 = 0)) hi
        rw [hsum, eval1, Real.norm_eq_abs, sq_abs]
      dsimp only [A_full]
      rw [norm_sq_stackedOp, mul_pow, PiLp.norm_sq_eq_of_L2]
      have huniv_u : (Finset.univ : Finset (Fin I.rowDims.length)) = {u₀, u₁} := by
        ext ⟨u, hu⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, u₀, u₁,
          true_iff]
        omega
      have hu01 : u₀ ≠ u₁ := by simp [Fin.ext_iff, u₀, u₁]
      have huniv_j : (Finset.univ : Finset (Fin I.ambientDim)) = {j₀, j₁} := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, j₀, j₁,
          true_iff]
        omega
      have hj01 : j₀ ≠ j₁ := by simp [Fin.ext_iff, j₀, j₁]
      rw [huniv_u, Finset.sum_pair hu01, huniv_j, Finset.sum_pair hj01, hu0, hu1]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))).mp hsq
  have hsv_ge : (lam : ℝ) ≤ A_full.singularValues 1 :=
    singularValue_ge_of_norm_eq A_full ⊤
      (by rw [finrank_top, finrank_euclideanSpace_fin, hamb]; omega) fun x _ ↦ hnorm_id x
  have hnr : 2 ≤ numericalRank A_full
      (Real.sqrt ((Finset.univ : Finset (Fin I.rowDims.length)).card : ℝ) * ε) := by
    by_contra! hle
    have hle1 : numericalRank A_full
        (Real.sqrt ((Finset.univ : Finset (Fin I.rowDims.length)).card : ℝ) * ε) ≤ 1 := by
      omega
    rw [numericalRank_le_iff _ (mul_nonneg (Real.sqrt_nonneg _) hε) 1] at hle1
    simp only [Finset.card_univ, Fintype.card_fin, hlen, Nat.cast_ofNat] at hle1
    linarith
  obtain ⟨hlb, _⟩ := approxFrontier_bracket I.toLinearMaps (K := 1) (by decide) hε
  let S : Set ℕ := { m : ℕ |
    ∃ P : Finpartition (Finset.univ : Finset (Fin I.rowDims.length)),
      P.parts.card ≤ 1 ∧
      P.parts.sup (fun C ↦ numericalRank (stackedOp I.toLinearMaps C)
        (Real.sqrt (C.card : ℝ) * ε)) = m }
  have hS_ne : S.Nonempty := by
    let P0 := Finpartition.indiscrete
      (Finset.Nonempty.ne_empty ⟨u₀, Finset.mem_univ u₀⟩)
    exact ⟨_, P0, by simp [P0], rfl⟩
  have h2_le_sInf : 2 ≤ sInf S := by
    refine le_csInf hS_ne ?_
    rintro m ⟨P, hcard, rfl⟩
    obtain ⟨C, hC, _⟩ := P.exists_mem (Finset.mem_univ u₀)
    have hcard1 : P.parts.card = 1 := le_antisymm hcard (Finset.card_pos.mpr ⟨C, hC⟩)
    obtain ⟨C₀, hparts⟩ := Finset.card_eq_one.mp hcard1
    have hCC₀ : C = C₀ := Finset.mem_singleton.mp (hparts ▸ hC)
    subst hCC₀
    have hC_univ : C = Finset.univ := by
      have hsup := P.sup_parts
      rw [hparts, Finset.sup_singleton, id_eq] at hsup
      exact hsup
    have hle_sup := Finset.le_sup (f := fun D ↦
      numericalRank (stackedOp I.toLinearMaps D)
        (Real.sqrt (D.card : ℝ) * ε)) hC
    rw [hC_univ] at hle_sup
    exact hnr.trans hle_sup
  have h2_le_approx : 2 ≤ approxFrontier I.toLinearMaps 1 ε :=
    h2_le_sInf.trans hlb
  dsimp only [I] at h2_le_approx
  omega

private lemma coreTaskFrontier_approxFrontier_eq {P : ThreePartitionInstance}
    (hW : P.IsWellFormed) (hm : 1 ≤ P.numTriples) {ε : ℝ} (hε : 0 ≤ ε) :
    let lam := approxScaleFactor ε P
    approxFrontier (coreTaskFrontier lam P).toLinearMaps P.numTriples ε =
      exactFrontier (coreTaskFrontier lam P).toLinearMaps P.numTriples := by
  intro lam
  have hlam : 1 ≤ lam := one_le_approxScaleFactor ε P
  have hW' := hW
  rw [ThreePartitionInstance.isWellFormed_iff] at hW'
  have hstrict : ∀ C : Finset (Fin (coreTaskFrontier lam P).rowDims.length),
      Real.sqrt (C.card : ℝ) * ε < (lam : ℝ) := fun C ↦ by
    have hC_le : C.card ≤ 3 * P.numTriples := by
      calc C.card
          ≤ (Finset.univ : Finset (Fin (coreTaskFrontier lam P).rowDims.length)).card :=
            Finset.card_le_univ C
        _ = (coreTaskFrontier lam P).rowDims.length := Fintype.card_fin _
        _ = P.items.length := rfl
        _ = 3 * P.numTriples := hW'.1
    have hJ_pos : 1 ≤ 3 * P.numTriples := by omega
    have hsqrt_le : Real.sqrt (C.card : ℝ) ≤ 3 * (P.numTriples : ℝ) := by
      have h1 : Real.sqrt (C.card : ℝ) ≤ Real.sqrt (3 * (P.numTriples : ℝ)) := by
        refine Real.sqrt_le_sqrt ?_
        exact_mod_cast hC_le
      have h2 : Real.sqrt (3 * (P.numTriples : ℝ)) ≤ 3 * (P.numTriples : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hm1 : (1 : ℝ) ≤ 3 * (P.numTriples : ℝ) := by exact_mod_cast hJ_pos
        nlinarith
      exact h1.trans h2
    have hceil : ε < (Nat.ceil ε : ℝ) + 1 := (Nat.le_ceil ε).trans_lt (by linarith)
    have hmax : max 1 P.numTriples = P.numTriples := max_eq_right hm
    have hlam_eq : (lam : ℝ) = ((Nat.ceil ε : ℝ) + 1) * (3 * (P.numTriples : ℝ)) := by
      dsimp only [lam]
      rw [approxScaleFactor_def, hmax]
      push_cast
      rfl
    have hJ_posR : (0 : ℝ) < 3 * (P.numTriples : ℝ) := by exact_mod_cast hJ_pos
    rw [hlam_eq]
    calc Real.sqrt (C.card : ℝ) * ε
        ≤ (3 * (P.numTriples : ℝ)) * ε := mul_le_mul_of_nonneg_right hsqrt_le hε
      _ < (3 * (P.numTriples : ℝ)) * ((Nat.ceil ε : ℝ) + 1) :=
          mul_lt_mul_of_pos_left hceil hJ_posR
      _ = ((Nat.ceil ε : ℝ) + 1) * (3 * (P.numTriples : ℝ)) := mul_comm _ _
  have hnr_eq : ∀ (C : Finset (Fin (coreTaskFrontier lam P).rowDims.length)) {τ : ℝ},
      0 ≤ τ → τ < (lam : ℝ) →
      numericalRank (stackedOp (coreTaskFrontier lam P).toLinearMaps C) τ =
        stackedRank (coreTaskFrontier lam P).toLinearMaps C := fun C {τ} hτ0 hτ_lt ↦ by
    let A := stackedOp (coreTaskFrontier lam P).toLinearMaps C
    let rk := stackedRank (coreTaskFrontier lam P).toLinearMaps C
    have hrk_eq : Module.finrank ℝ (LinearMap.range A) = rk := by
      dsimp [rk]
      rw [stackedRank_def, taskRank_def]
    have hle : numericalRank A τ ≤ rk := by
      rw [numericalRank_le_iff A hτ0 rk]
      rw [A.singularValues_eq_zero_iff_le_finrank_range.mpr hrk_eq.le]
      exact hτ0
    have hge : rk ≤ numericalRank A τ := by
      rcases Nat.eq_zero_or_pos rk with hrk0 | hrk_pos
      · omega
      · by_contra! hlt
        have hle' : numericalRank A τ ≤ rk - 1 := by omega
        rw [numericalRank_le_iff A hτ0 (rk - 1)] at hle'
        have hsv := coreTaskFrontier_singularValue_ge lam P C (p := rk - 1) (by omega)
        linarith
    exact le_antisymm hle hge
  obtain ⟨hlb, hub⟩ := approxFrontier_bracket (coreTaskFrontier lam P).toLinearMaps hm hε
  have hnr_upper : ∀ C : Finset (Fin (coreTaskFrontier lam P).rowDims.length),
      numericalRank (stackedOp (coreTaskFrontier lam P).toLinearMaps C) ε =
        stackedRank (coreTaskFrontier lam P).toLinearMaps C := fun C ↦ by
    rcases (Finset.eq_empty_or_nonempty C) with rfl | hne
    · rw [stackedRank_empty]
      rw [← Nat.le_zero, numericalRank_le_iff _ hε 0]
      let A0 := stackedOp (coreTaskFrontier lam P).toLinearMaps ∅
      have hfin0 : Module.finrank ℝ (LinearMap.range A0) = 0 := by
        rw [← taskRank_def, ← stackedRank_def, stackedRank_empty]
      rw [A0.singularValues_eq_zero_iff_le_finrank_range.mpr hfin0.le]
      exact hε
    · have hc1 : (1 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
      have hsqrt1 : 1 ≤ Real.sqrt (C.card : ℝ) := Real.one_le_sqrt.mpr hc1
      have hε_lt : ε < (lam : ℝ) :=
        (le_mul_of_one_le_left hε hsqrt1).trans_lt (hstrict C)
      exact hnr_eq C hε hε_lt
  have hnr_lower : ∀ C : Finset (Fin (coreTaskFrontier lam P).rowDims.length),
      numericalRank (stackedOp (coreTaskFrontier lam P).toLinearMaps C)
          (Real.sqrt (C.card : ℝ) * ε) =
        stackedRank (coreTaskFrontier lam P).toLinearMaps C := fun C ↦
    hnr_eq C (mul_nonneg (Real.sqrt_nonneg _) hε) (hstrict C)
  have hlb_eq : sInf { m : ℕ |
      ∃ Part : Finpartition (Finset.univ : Finset (Fin (coreTaskFrontier lam P).rowDims.length)),
        Part.parts.card ≤ P.numTriples ∧
        Part.parts.sup (fun C ↦ numericalRank
          (stackedOp (coreTaskFrontier lam P).toLinearMaps C)
          (Real.sqrt (C.card : ℝ) * ε)) = m } =
      exactFrontier (coreTaskFrontier lam P).toLinearMaps P.numTriples := by
    rw [exactFrontier_eq_sInf_sup_stackedRank _ hm]
    congr 1; ext m
    constructor <;> rintro ⟨Part, hcard, hsup⟩ <;> refine ⟨Part, hcard, ?_⟩
    · simp_rw [hnr_lower] at hsup; exact hsup
    · simp_rw [← hnr_lower] at hsup; exact hsup
  have hub_eq : sInf { m : ℕ |
      ∃ Part : Finpartition (Finset.univ : Finset (Fin (coreTaskFrontier lam P).rowDims.length)),
        Part.parts.card ≤ P.numTriples ∧
        Part.parts.sup (fun C ↦ numericalRank
          (stackedOp (coreTaskFrontier lam P).toLinearMaps C) ε) = m } =
      exactFrontier (coreTaskFrontier lam P).toLinearMaps P.numTriples := by
    rw [exactFrontier_eq_sInf_sup_stackedRank _ hm]
    congr 1; ext m
    constructor <;> rintro ⟨Part, hcard, hsup⟩ <;> refine ⟨Part, hcard, ?_⟩
    · simp_rw [hnr_upper] at hsup; exact hsup
    · simp_rw [← hnr_upper] at hsup; exact hsup
  rw [hlb_eq] at hlb
  rw [hub_eq] at hub
  exact le_antisymm hub hlb

theorem threePartitionToFrontier_mem_disjointCoord_iff (P : ThreePartitionInstance) :
    P ∈ threePartitionLanguage ↔
      threePartitionToFrontier P ∈ disjointCoordTaskFrontierLanguage := by
  rw [mem_threePartitionLanguage_iff, mem_disjointCoordTaskFrontierLanguage_iff,
    threePartitionToFrontier_def]
  have hW : (scaledThreePartitionToFrontier 1 P).IsWellFormed :=
    scaledThreePartitionToFrontier_isWellFormed 1 P
  have hD : (scaledThreePartitionToFrontier 1 P).IsDisjointCoord :=
    threePartitionToFrontier_isDisjointCoord P
  refine ⟨fun ⟨hPW, hP⟩ ↦ ⟨hW, hD, ?_⟩, fun ⟨_, _, hfront⟩ ↦ ?_⟩
  · by_cases hm0 : P.numTriples = 0
    · have hI : scaledThreePartitionToFrontier 1 P = scaledYesWitness 1 := by
        simp only [scaledThreePartitionToFrontier_def, ite_eq_left hPW, ite_eq_left hm0]
      rw [hI]
      change exactFrontier (scaledYesWitness 1).toLinearMaps 2 ≤ 1
      have h0 := scaledYesWitness_approxFrontier_le 1 le_rfl
      rwa [approxFrontier_zero] at h0
    · have hI : scaledThreePartitionToFrontier 1 P = coreTaskFrontier 1 P := by
        simp only [scaledThreePartitionToFrontier_def, ite_eq_left hPW, ite_eq_right hm0]
      rw [hI]
      change exactFrontier (coreTaskFrontier 1 P).toLinearMaps P.numTriples ≤ P.bound
      exact (coreTaskFrontier_exactFrontier_le_iff 1 le_rfl hPW
        (Nat.pos_of_ne_zero hm0)).mpr hP
  · by_cases hPW : P.IsWellFormed
    · refine ⟨hPW, ?_⟩
      by_cases hm0 : P.numTriples = 0
      · rw [ThreePartitionInstance.hasThreePartition_iff]
        have hlen0 : P.items.length = 0 := by
          rw [ThreePartitionInstance.isWellFormed_iff] at hPW; omega
        refine ⟨fun i ↦ absurd i.2 (by omega), fun j ↦ absurd j.2 (by omega)⟩
      · have hI : scaledThreePartitionToFrontier 1 P = coreTaskFrontier 1 P := by
          simp only [scaledThreePartitionToFrontier_def, ite_eq_left hPW, ite_eq_right hm0]
        rw [hI] at hfront
        change exactFrontier (coreTaskFrontier 1 P).toLinearMaps P.numTriples ≤ P.bound at hfront
        exact (coreTaskFrontier_exactFrontier_le_iff 1 le_rfl hPW
          (Nat.pos_of_ne_zero hm0)).mp hfront
    · have hI : scaledThreePartitionToFrontier 1 P = scaledNoWitness 1 := by
        simp only [scaledThreePartitionToFrontier_def, ite_eq_right hPW]
      rw [hI] at hfront
      have hgt := scaledNoWitness_one_lt_approxFrontier (lam := 1) (ε := 0) le_rfl (by simp)
      rw [approxFrontier_zero] at hgt
      change exactFrontier (scaledNoWitness 1).toLinearMaps 1 ≤ 1 at hfront
      omega

theorem threePartitionToFrontier_mem_exact_iff (P : ThreePartitionInstance) :
    P ∈ threePartitionLanguage ↔ threePartitionToFrontier P ∈ exactTaskFrontierLanguage := by
  rw [threePartitionToFrontier_mem_disjointCoord_iff, mem_disjointCoordTaskFrontierLanguage_iff,
    mem_exactTaskFrontierLanguage_iff]
  have hD := threePartitionToFrontier_isDisjointCoord P
  tauto

theorem scaledThreePartitionToFrontier_mem_approx_iff {ε : ℝ} (hε : 0 ≤ ε)
    (P : ThreePartitionInstance) :
    P ∈ threePartitionLanguage ↔
      scaledThreePartitionToFrontier (approxScaleFactor ε P) P ∈ approxTaskFrontierLanguage ε := by
  let lam := approxScaleFactor ε P
  have hlam : 1 ≤ lam := one_le_approxScaleFactor ε P
  have hW : (scaledThreePartitionToFrontier lam P).IsWellFormed :=
    scaledThreePartitionToFrontier_isWellFormed lam P
  rw [mem_threePartitionLanguage_iff, mem_approxTaskFrontierLanguage_iff]
  constructor
  · rintro ⟨hPW, hP⟩
    refine ⟨hW, ?_⟩
    by_cases hm0 : P.numTriples = 0
    · have hI : scaledThreePartitionToFrontier lam P = scaledYesWitness lam := by
        simp only [scaledThreePartitionToFrontier_def, ite_eq_left hPW, ite_eq_left hm0]
      rw [hI]
      change approxFrontier (scaledYesWitness lam).toLinearMaps 2 ε ≤ 1
      exact scaledYesWitness_approxFrontier_le lam hε
    · have hI : scaledThreePartitionToFrontier lam P = coreTaskFrontier lam P := by
        simp only [scaledThreePartitionToFrontier_def, ite_eq_left hPW, ite_eq_right hm0]
      rw [hI]
      change approxFrontier (coreTaskFrontier lam P).toLinearMaps P.numTriples ε ≤ P.bound
      rw [coreTaskFrontier_approxFrontier_eq hPW (Nat.pos_of_ne_zero hm0) hε]
      exact (coreTaskFrontier_exactFrontier_le_iff lam hlam hPW
        (Nat.pos_of_ne_zero hm0)).mpr hP
  · rintro ⟨_, hfront⟩
    by_cases hPW : P.IsWellFormed
    · refine ⟨hPW, ?_⟩
      by_cases hm0 : P.numTriples = 0
      · rw [ThreePartitionInstance.hasThreePartition_iff]
        have hlen0 : P.items.length = 0 := by
          rw [ThreePartitionInstance.isWellFormed_iff] at hPW; omega
        refine ⟨fun i ↦ absurd i.2 (by omega), fun j ↦ absurd j.2 (by omega)⟩
      · have hI : scaledThreePartitionToFrontier lam P = coreTaskFrontier lam P := by
          simp only [scaledThreePartitionToFrontier_def, ite_eq_left hPW, ite_eq_right hm0]
        rw [hI] at hfront
        change approxFrontier (coreTaskFrontier lam P).toLinearMaps P.numTriples ε ≤ P.bound
          at hfront
        rw [coreTaskFrontier_approxFrontier_eq hPW (Nat.pos_of_ne_zero hm0) hε] at hfront
        exact (coreTaskFrontier_exactFrontier_le_iff lam hlam hPW
          (Nat.pos_of_ne_zero hm0)).mp hfront
    · have hI : scaledThreePartitionToFrontier lam P = scaledNoWitness lam := by
        simp only [scaledThreePartitionToFrontier_def, ite_eq_right hPW]
      rw [hI] at hfront
      change approxFrontier (scaledNoWitness lam).toLinearMaps 1 ε ≤ 1 at hfront
      have hlam_ge : (Nat.ceil ε + 1) * 3 ≤ lam := by
        dsimp only [lam]
        rw [approxScaleFactor_def]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (le_max_left 1 P.numTriples))
      have hstrict : Real.sqrt (2 : ℝ) * ε < (lam : ℝ) := by
        have hsqrt : Real.sqrt (2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hceil : ε < (Nat.ceil ε : ℝ) + 1 := (Nat.le_ceil ε).trans_lt (by linarith)
        have hlamR : (((Nat.ceil ε + 1) * 3 : ℕ) : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam_ge
        push_cast at hlamR
        nlinarith [Real.sqrt_nonneg 2]
      have hgt := scaledNoWitness_one_lt_approxFrontier hε hstrict
      omega

end SpectralAndRank

/-! ### Section 3: Polynomial-Time Computability of the Unary Reductions -/

section PolyTimeReduction

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma pnat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (n : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ n) := computableInPolyTime_const ea unaryUnit n

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pappB {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pencU {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeUnaryNat (f x)) :=
  hf.comp computableInPolyTime_encodeUnaryNat

private lemma threePartitionToNatList_poly :
    ComputableInPolyTime encodeUnaryThreePartition encodeUnaryNatList
      ThreePartitionInstance.toNatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun P ↦
    (encodeUnaryThreePartition_def P).symm

private lemma threePartitionGetD_poly {α αΓ : Type} {ea : α → List αΓ}
    {fP : α → ThreePartitionInstance} {idx : α → ℕ}
    (hfP : ComputableInPolyTime ea encodeUnaryThreePartition fP)
    (hidx : ComputableInPolyTime ea unaryUnit idx) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (fP x).toNatList.getD (idx x) 0) :=
  ((hfP.comp threePartitionToNatList_poly).prodMk hidx).comp
    computableInPolyTime_getD_unaryNatList

private def threePartitionItemsLen (P : ThreePartitionInstance) : ℕ := P.toNatList.length - 2

private lemma threePartitionItemsLen_eq (P : ThreePartitionInstance) :
    threePartitionItemsLen P = P.items.length := by
  rw [threePartitionItemsLen, ThreePartitionInstance.toNatList_def]
  rfl

private lemma threePartitionItemsLen_poly :
    ComputableInPolyTime encodeUnaryThreePartition unaryUnit threePartitionItemsLen :=
  psub (threePartitionToNatList_poly.comp computableInPolyTime_length_unaryNatList) (pnat 2)

private lemma length_flatMap_replicate (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).flatMap fun i ↦ List.replicate (f i) true).length =
      ((List.range N).map f).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, List.length_replicate, ih, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_singleton]

private lemma map_range_getD_items (P : ThreePartitionInstance) :
    (List.range P.items.length).map (fun i ↦ P.toNatList.getD (2 + i) 0) = P.items := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, ThreePartitionInstance.toNatList_def,
    List.getD_eq_getElem?_getD]
  rw [show 2 + i = i + 1 + 1 from by omega]
  simp [hi]

private def threePartitionItemsSum (P : ThreePartitionInstance) : ℕ :=
  ((List.range (threePartitionItemsLen P)).flatMap fun i ↦
    List.replicate (P.toNatList.getD (2 + i) 0) true).length

private lemma threePartitionItemsSum_eq (P : ThreePartitionInstance) :
    threePartitionItemsSum P = P.items.sum := by
  rw [threePartitionItemsSum, length_flatMap_replicate, threePartitionItemsLen_eq,
    map_range_getD_items]

private lemma threePartitionItemsSum_poly :
    ComputableInPolyTime encodeUnaryThreePartition unaryUnit threePartitionItemsSum :=
  (threePartitionItemsLen_poly.build_flatMap_bool
    (((threePartitionGetD_poly pfst (padd (pnat 2) psnd)).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate)).comp
    (computableInPolyTime_length (id : List Bool → List Bool))

private def threePartitionWellFormedBool (P : ThreePartitionInstance) : Bool :=
  let m := P.toNatList.getD 0 0
  let B := P.toNatList.getD 1 0
  let len := threePartitionItemsLen P
  let s := threePartitionItemsSum P
  decide (len = 3 * m) &&
    ((List.range len).all fun i ↦
      let a := P.toNatList.getD (2 + i) 0
      decide (0 < a) && decide (B < 4 * a) && decide (2 * a < B)) &&
    decide (s = m * B)

private lemma threePartitionWellFormedBool_eq_true_iff (P : ThreePartitionInstance) :
    threePartitionWellFormedBool P = true ↔ P.IsWellFormed := by
  have hm : P.toNatList.getD 0 0 = P.numTriples := by
    simp [ThreePartitionInstance.toNatList_def]
  have hB : P.toNatList.getD 1 0 = P.bound := by
    simp [ThreePartitionInstance.toNatList_def]
  simp only [threePartitionWellFormedBool, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, threePartitionItemsLen_eq, threePartitionItemsSum_eq,
    hm, hB, ThreePartitionInstance.isWellFormed_iff]
  constructor
  · rintro ⟨⟨hlen, hall⟩, hsum⟩
    refine ⟨hlen, fun a ha ↦ ?_, hsum⟩
    rw [List.mem_iff_getElem] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    have hget : P.toNatList.getD (2 + i) 0 = P.items[i] := by
      have := congrArg (fun xs : List ℕ ↦ xs[i]?) (map_range_getD_items P)
      simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some,
        List.getElem?_eq_getElem hi, Option.some.injEq] at this
      exact this
    have hspec := hall i hi
    rw [hget] at hspec
    exact ⟨hspec.1.1, hspec.1.2, hspec.2⟩
  · rintro ⟨hlen, hall, hsum⟩
    refine ⟨⟨hlen, fun i hi ↦ ?_⟩, hsum⟩
    have hget : P.toNatList.getD (2 + i) 0 = P.items[i] := by
      have := congrArg (fun xs : List ℕ ↦ xs[i]?) (map_range_getD_items P)
      simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some,
        List.getElem?_eq_getElem hi, Option.some.injEq] at this
      exact this
    rw [hget]
    have hspec := hall (P.items[i]'hi) (List.getElem_mem hi)
    exact ⟨⟨hspec.1, hspec.2.1⟩, hspec.2.2⟩

private lemma threePartitionWellFormedBool_poly :
    ComputableInPolyTime encodeUnaryThreePartition encodeBool threePartitionWellFormedBool := by
  let cid := computableInPolyTime_id encodeUnaryThreePartition
  let hm := threePartitionGetD_poly cid (pnat 0)
  let hB := threePartitionGetD_poly cid (pnat 1)
  let hlen := threePartitionItemsLen_poly
  let hs := threePartitionItemsSum_poly
  let h1 := peq hlen (pmul (pnat 3) hm)
  let ha := threePartitionGetD_poly pfst (padd (pnat 2) psnd)
  let hB' := threePartitionGetD_poly (pfst (eb := unaryUnit)) (pnat 1)
  let h2 := hlen.forall_lt
    (((plt (pnat 0) ha).and (plt hB' (pmul (pnat 4) ha))).and
      (plt (pmul (pnat 2) ha) hB'))
  let h3 := peq hs (pmul hm hB)
  exact ((h1.and h2).and h3).of_eq fun _ ↦ rfl

private lemma encodeUnaryTaskFrontier_scaledNoWitness (lam : ℕ) :
    encodeUnaryTaskFrontier (scaledNoWitness lam) =
      encodeUnaryNat 2 ++ encodeUnaryNat 1 ++ encodeUnaryNat 1 ++ encodeUnaryNat 2 ++
        encodeUnaryNat 1 ++ encodeUnaryNat 1 ++ encodeUnaryNat (2 * lam) ++
        encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat (2 * lam) := by
  rw [encodeUnaryTaskFrontier_def, LinearTaskFrontierInstance.toNatList_def, scaledNoWitness_def]
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, intToNat_natCast,
    intToNat_zero, encodeUnaryNatList_cons, encodeUnaryNatList_nil, List.append_nil,
    List.append_assoc, List.length_cons, List.length_nil]

private lemma encodeUnaryTaskFrontier_scaledYesWitness (lam : ℕ) :
    encodeUnaryTaskFrontier (scaledYesWitness lam) =
      encodeUnaryNat 2 ++ encodeUnaryNat 2 ++ encodeUnaryNat 1 ++ encodeUnaryNat 2 ++
        encodeUnaryNat 1 ++ encodeUnaryNat 1 ++ encodeUnaryNat (2 * lam) ++
        encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat (2 * lam) := by
  rw [encodeUnaryTaskFrontier_def, LinearTaskFrontierInstance.toNatList_def, scaledYesWitness_def]
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, intToNat_natCast,
    intToNat_zero, encodeUnaryNatList_cons, encodeUnaryNatList_nil, List.append_nil,
    List.append_assoc, List.length_cons, List.length_nil]

private lemma encodeUnaryTaskFrontier_coreTaskFrontier (lam : ℕ) (P : ThreePartitionInstance) :
    encodeUnaryTaskFrontier (coreTaskFrontier lam P) =
      encodeUnaryNat (threePartitionItemsSum P) ++
      encodeUnaryNat (P.toNatList.getD 0 0) ++
      encodeUnaryNat (P.toNatList.getD 1 0) ++
      encodeUnaryNat (threePartitionItemsLen P) ++
      ((List.range (threePartitionItemsLen P)).flatMap fun i ↦
        encodeUnaryNat (P.toNatList.getD (2 + i) 0)) ++
      ((List.range (threePartitionItemsSum P * threePartitionItemsSum P)).flatMap fun idx ↦
        encodeUnaryNat (if idx / threePartitionItemsSum P = idx % threePartitionItemsSum P then
          2 * lam else 0)) := by
  have hm : P.toNatList.getD 0 0 = P.numTriples := by
    simp [ThreePartitionInstance.toNatList_def]
  have hB : P.toNatList.getD 1 0 = P.bound := by
    simp [ThreePartitionInstance.toNatList_def]
  have hrow : encodeUnaryNatList P.items =
      (List.range (threePartitionItemsLen P)).flatMap fun i ↦
        encodeUnaryNat (P.toNatList.getD (2 + i) 0) := by
    rw [← List.flatMap_map (g := encodeUnaryNat)
      (f := fun i ↦ P.toNatList.getD (2 + i) 0) (l := List.range (threePartitionItemsLen P))]
    rw [threePartitionItemsLen_eq, map_range_getD_items, encodeUnaryNatList_def]
  have hent : encodeUnaryNatList
      (((List.range (P.items.sum * P.items.sum)).map fun idx ↦
        if idx / P.items.sum = idx % P.items.sum then (lam : ℤ) else 0).map intToNat) =
      (List.range (threePartitionItemsSum P * threePartitionItemsSum P)).flatMap fun idx ↦
        encodeUnaryNat (if idx / threePartitionItemsSum P = idx % threePartitionItemsSum P then
          2 * lam else 0) := by
    rw [threePartitionItemsSum_eq, encodeUnaryNatList_def, List.map_map, List.flatMap_map]
    refine List.flatMap_congr fun idx _ ↦ ?_
    dsimp only [Function.comp_def]
    split_ifs <;> simp
  rw [encodeUnaryTaskFrontier_def, LinearTaskFrontierInstance.toNatList_def, coreTaskFrontier_def]
  dsimp only
  rw [encodeUnaryNatList_append, encodeUnaryNatList_append, threePartitionItemsSum_eq, hm, hB,
    ← hrow, hent, ← threePartitionItemsSum_eq]
  simp only [encodeUnaryNatList_cons, encodeUnaryNatList_nil, List.append_nil,
    threePartitionItemsLen_eq, List.append_assoc]

private lemma computableInPolyTime_scaledThreePartitionToFrontier
    (lamFn : ThreePartitionInstance → ℕ)
    (hlam : ComputableInPolyTime encodeUnaryThreePartition unaryUnit lamFn) :
    ComputableInPolyTime encodeUnaryThreePartition encodeUnaryTaskFrontier
      (fun P ↦ scaledThreePartitionToFrontier (lamFn P) P) := by
  let cid := computableInPolyTime_id encodeUnaryThreePartition
  let hd := pmul (pnat 2) hlam
  let h0 : ComputableInPolyTime encodeUnaryThreePartition (id : List Bool → List Bool)
      (fun _ ↦ encodeUnaryNat 0) :=
    pconst (eb := (id : List Bool → List Bool)) (encodeUnaryNat 0)
  let h1 : ComputableInPolyTime encodeUnaryThreePartition (id : List Bool → List Bool)
      (fun _ ↦ encodeUnaryNat 1) :=
    pconst (eb := (id : List Bool → List Bool)) (encodeUnaryNat 1)
  let h2 : ComputableInPolyTime encodeUnaryThreePartition (id : List Bool → List Bool)
      (fun _ ↦ encodeUnaryNat 2) :=
    pconst (eb := (id : List Bool → List Bool)) (encodeUnaryNat 2)
  let hNo : ComputableInPolyTime encodeUnaryThreePartition (id : List Bool → List Bool)
      (fun P ↦ encodeUnaryTaskFrontier (scaledNoWitness (lamFn P))) :=
    (pappB h2 (pappB h1 (pappB h1 (pappB h2 (pappB h1 (pappB h1
      (pappB (pencU hd) (pappB h0 (pappB h0 (pencU hd)))))))))).of_eq fun P ↦ by
    rw [encodeUnaryTaskFrontier_scaledNoWitness]; simp only [List.append_assoc]
  let hYes : ComputableInPolyTime encodeUnaryThreePartition (id : List Bool → List Bool)
      (fun P ↦ encodeUnaryTaskFrontier (scaledYesWitness (lamFn P))) :=
    (pappB h2 (pappB h2 (pappB h1 (pappB h2 (pappB h1 (pappB h1
      (pappB (pencU hd) (pappB h0 (pappB h0 (pencU hd)))))))))).of_eq fun P ↦ by
    rw [encodeUnaryTaskFrontier_scaledYesWitness]; simp only [List.append_assoc]
  let hm := threePartitionGetD_poly cid (pnat 0)
  let hB := threePartitionGetD_poly cid (pnat 1)
  let hlen := threePartitionItemsLen_poly
  let hs := threePartitionItemsSum_poly
  let hrowBits : ComputableInPolyTime encodeUnaryThreePartition (id : List Bool → List Bool)
      (fun P ↦ (List.range (threePartitionItemsLen P)).flatMap fun i ↦
        encodeUnaryNat (P.toNatList.getD (2 + i) 0)) :=
    hlen.build_flatMap_bool (pencU (threePartitionGetD_poly pfst (padd (pnat 2) psnd)))
  let hs' : ComputableInPolyTime (encodeProdList encodeUnaryThreePartition unaryUnit) unaryUnit
      (fun x ↦ threePartitionItemsSum x.1) :=
    (pfst (eb := unaryUnit)).comp hs
  have hentBody : ComputableInPolyTime (encodeProdList encodeUnaryThreePartition unaryUnit)
      unaryUnit
      (fun p ↦ if p.2 / threePartitionItemsSum p.1 = p.2 % threePartitionItemsSum p.1 then
        2 * lamFn p.1 else 0) :=
    (ComputableInPolyTime.ite
      (peq (pdiv psnd hs') (pmod psnd hs'))
      (pmul (pnat 2) ((pfst (eb := unaryUnit)).comp hlam)) (pnat 0)).of_eq fun _ ↦ by
      simp only [Function.comp_apply, decide_eq_true_eq]
  let hentBits : ComputableInPolyTime encodeUnaryThreePartition (id : List Bool → List Bool)
      (fun P ↦ (List.range (threePartitionItemsSum P * threePartitionItemsSum P)).flatMap
        fun idx ↦ encodeUnaryNat
          (if idx / threePartitionItemsSum P = idx % threePartitionItemsSum P then
            2 * lamFn P else 0)) :=
    (pmul hs hs).build_flatMap_bool (pencU hentBody)
  let hCore : ComputableInPolyTime encodeUnaryThreePartition (id : List Bool → List Bool)
      (fun P ↦ encodeUnaryTaskFrontier (coreTaskFrontier (lamFn P) P)) :=
    (pappB (pencU hs) (pappB (pencU hm) (pappB (pencU hB) (pappB (pencU hlen)
      (pappB hrowBits hentBits))))).of_eq fun P ↦ by
    rw [encodeUnaryTaskFrontier_coreTaskFrontier]; simp only [id_eq, List.append_assoc]
  have hm0 : ComputableInPolyTime encodeUnaryThreePartition encodeBool
      (fun P ↦ decide (P.numTriples = 0)) :=
    (peq hm (pnat 0)).of_eq fun P ↦ by simp [ThreePartitionInstance.toNatList_def]
  refine (ComputableInPolyTime.ite threePartitionWellFormedBool_poly
    (ComputableInPolyTime.ite hm0 hYes hCore) hNo).of_encode_eq fun P ↦ ?_
  rw [scaledThreePartitionToFrontier_def]
  by_cases hPW : P.IsWellFormed
  · have hWF_t : threePartitionWellFormedBool P = true :=
      (threePartitionWellFormedBool_eq_true_iff P).mpr hPW
    simp only [ite_eq_left hPW, hWF_t, ↓reduceIte]
    by_cases hm_eq0 : P.numTriples = 0
    · simp only [decide_eq_true_eq, ite_eq_left hm_eq0]
    · simp only [decide_eq_true_eq, ite_eq_right hm_eq0]
  · have hWF_f : threePartitionWellFormedBool P = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hPW ((threePartitionWellFormedBool_eq_true_iff P).mp ht)
    simp only [ite_eq_right hPW, hWF_f, Bool.false_eq_true, ↓reduceIte]

private lemma computableInPolyTime_threePartitionToFrontier :
    ComputableInPolyTime encodeUnaryThreePartition encodeUnaryTaskFrontier
      threePartitionToFrontier :=
  (computableInPolyTime_scaledThreePartitionToFrontier (fun _ ↦ 1) (pnat 1)).of_eq fun P ↦
    (threePartitionToFrontier_def P).symm

private lemma computableInPolyTime_approxReduction (ε : ℝ) :
    ComputableInPolyTime encodeUnaryThreePartition encodeUnaryTaskFrontier
      (fun P ↦ scaledThreePartitionToFrontier (approxScaleFactor ε P) P) := by
  let cid := computableInPolyTime_id encodeUnaryThreePartition
  let hm := threePartitionGetD_poly cid (pnat 0)
  have hmax : ComputableInPolyTime encodeUnaryThreePartition unaryUnit
      (fun P ↦ max 1 P.numTriples) :=
    (ComputableInPolyTime.ite (plt hm (pnat 1)) (pnat 1) hm).of_eq fun P ↦ by
      simp only [id_eq, ThreePartitionInstance.toNatList_def, List.getD_cons_zero,
        decide_eq_true_eq]
      rw [Nat.max_def]
      split_ifs <;> omega
  have hlam : ComputableInPolyTime encodeUnaryThreePartition unaryUnit (approxScaleFactor ε) :=
    (pmul (pnat (Nat.ceil ε + 1)) (pmul (pnat 3) hmax)).of_eq fun P ↦
      (approxScaleFactor_def ε P).symm
  exact computableInPolyTime_scaledThreePartitionToFrontier (approxScaleFactor ε) hlam

end PolyTimeReduction

/-! ### Section 4: Strong NP-Completeness (`cor:nphard`) and Approximate Hardness (`cor:approxhard`)
-/

section MainCorollaries

/-- Unary polynomial-time reduction from `threePartitionLanguage` to
`disjointCoordTaskFrontierLanguage`. -/
theorem polyTimeManyOneReducible_threePartition_disjointCoord :
    PolyTimeManyOneReducible encodeUnaryThreePartition encodeUnaryTaskFrontier
      threePartitionLanguage disjointCoordTaskFrontierLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threePartitionToFrontier, computableInPolyTime_threePartitionToFrontier,
      threePartitionToFrontier_mem_disjointCoord_iff⟩

/-- Unary polynomial-time reduction from `threePartitionLanguage` to `exactTaskFrontierLanguage`. -/
theorem polyTimeManyOneReducible_threePartition_exact :
    PolyTimeManyOneReducible encodeUnaryThreePartition encodeUnaryTaskFrontier
      threePartitionLanguage exactTaskFrontierLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threePartitionToFrontier, computableInPolyTime_threePartitionToFrontier,
      threePartitionToFrontier_mem_exact_iff⟩

/-- **Corollary 2.5 (`cor:nphard`, restricted disjoint-coordinate version).**
Deciding $p^*(K) \le B$ is strongly $\mathrm{NP}$-complete even when restricted to linear task
families whose row spaces are pairwise disjoint coordinate subspaces with trivial common core. -/
theorem disjointCoordTaskFrontierLanguage_isStronglyNPComplete :
    IsStronglyNPComplete encodeBinaryTaskFrontier encodeUnaryTaskFrontier
      disjointCoordTaskFrontierLanguage :=
  IsStronglyNPComplete.of_manyOneReducible_unary
    polyTimeManyOneReducible_threeSAT_threePartition
    polyTimeManyOneReducible_threePartition_disjointCoord
    disjointCoordTaskFrontierLanguage_inNP

/-- **Corollary 2.5 (`cor:nphard`, general version).**
Deciding $p^*(K) \le B$ for an explicitly represented linear task family and advice budget $K$ is
strongly $\mathrm{NP}$-complete. -/
theorem exactTaskFrontierLanguage_isStronglyNPComplete :
    IsStronglyNPComplete encodeBinaryTaskFrontier encodeUnaryTaskFrontier
      exactTaskFrontierLanguage :=
  IsStronglyNPComplete.of_manyOneReducible_unary
    polyTimeManyOneReducible_threeSAT_threePartition
    polyTimeManyOneReducible_threePartition_exact
    exactTaskFrontierLanguage_inNP

/-- Unary polynomial-time reduction from `threePartitionLanguage` to
`approxTaskFrontierLanguage ε` for any fixed $\varepsilon \ge 0$. -/
theorem polyTimeManyOneReducible_threePartition_approx {ε : ℝ} (hε : 0 ≤ ε) :
    PolyTimeManyOneReducible encodeUnaryThreePartition encodeUnaryTaskFrontier
      threePartitionLanguage (approxTaskFrontierLanguage ε) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨fun P ↦ scaledThreePartitionToFrontier (approxScaleFactor ε P) P,
      computableInPolyTime_approxReduction ε,
      scaledThreePartitionToFrontier_mem_approx_iff hε⟩

/-- Strong $\mathrm{NP}$-hardness of `approxTaskFrontierLanguage ε` for any $\varepsilon \ge 0$. -/
theorem approxTaskFrontierLanguage_isStronglyNPHard_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    IsStronglyNPHard encodeUnaryTaskFrontier (approxTaskFrontierLanguage ε) :=
  IsStronglyNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_threePartition.trans
      (polyTimeManyOneReducible_threePartition_approx hε))

/-- **Corollary 2.9 (`cor:approxhard`).**
For any fixed tolerance $\varepsilon > 0$, deciding whether $p^*_{K,\varepsilon} \le B$ is
strongly $\mathrm{NP}$-hard. -/
theorem approxTaskFrontierLanguage_isStronglyNPHard {ε : ℝ} (hε : 0 < ε) :
    IsStronglyNPHard encodeUnaryTaskFrontier (approxTaskFrontierLanguage ε) :=
  approxTaskFrontierLanguage_isStronglyNPHard_nonneg hε.le

end MainCorollaries

end Papers.arxiv_2609_21523

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Tom Needham, Nathan
   Willey, "Certifiably Correct Fréchet Means in Orbit Spaces", arXiv:2610.24191 (v2),
   https://arxiv.org/abs/2610.24191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.IndependentSet
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2610_24191.Basic

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Complexity of Pairwise Alignment Under Permutation Matrix Conjugation

This file formalizes the computational complexity of pairwise alignment for the orthogonal
conjugation action of the symmetric group $S_n$ on $\mathbb{R}^{n \times n}$, from Section 3.1
(`Alignment.tex`) of Mixon, Needham, and Willey,
*Certifiably Correct Fréchet Means in Orbit Spaces* (`arXiv:2610.24191v2`), under standard Lean
axioms:

* Orthogonal conjugation action `permConjAct` of $S_n$ on $\mathbb{R}^{n \times n} \cong
  \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\, n \times \mathrm{Fin}\, n)$,
  subgroup `permConjGroup n`, and Frobenius inner-product formula for squared orbital distance.
* Equivalent characterizations of pairwise-aligning permutations $\sigma \in S_n$ achieving the
  quotient distance (`orbitDist`), minimizing Euclidean distance over the orbit, or maximizing
  Frobenius inner product.
* Exact Hamiltonian-cycle characterizations for $n \ge 3$ by aligning the adjacency matrix of
  `SimpleGraph.cycleGraph n` with that of $H$ (`SimpleGraph.IsHamiltonian`), both in terms of the
  global orbital distance / inner-product supremum and in terms of any single pairwise-aligning
  permutation $\sigma \in S_n$ (aligning $A_H$ to $A_{C_n}$ or aligning $A_{C_n}$ to $A_H$).
* Polynomial-time Karp reduction from `hamiltonianCycleLanguage` to `permConjAlignLanguage`, and
  unconditional `Computability.IsNPHard`, `Computability.InNP`, and `Computability.IsNPComplete`
  for `permConjAlignLanguage` via reduction from `Computability.independentSetLanguage`.

## Source correspondence

* `Alignment.tex`, Section 3.1 (`\label{ex:perm_alignment_2}`, lines 215–220):
  `permConjAct`, `permConjHom`, `permConjGroup`, `orbitDist_permConjGroup_sq`,
  `orbitDist_permConjAct_eq_norm_sub_iff`, `norm_sub_permConjAct_eq_orbitDist_iff`,
  `norm_sub_permConjAct_eq_orbitDist_iff_forall_inner_le`, `graphAdjVec`,
  `isHamiltonian_iff_exists_inner_cycleGraph_ge`, `isHamiltonian_iff_orbitDist_cycleGraph_sq_le`,
  `isHamiltonian_iff_inner_of_norm_sub_eq_orbitDist`,
  `isHamiltonian_iff_norm_sub_sq_le_of_norm_sub_eq_orbitDist`,
  `isHamiltonian_iff_inner_of_align_cycleGraph`, `hamiltonianCycleLanguage`,
  `PermConjAlignInstance`, `encodePermConjAlign`, `permConjAlignLanguage`,
  `polyTimeManyOneReducible_hamiltonianCycle_permConjAlign`, `permConjAlignLanguage_isNPHard`,
  `permConjAlignLanguage_inNP`, `permConjAlignLanguage_isNPComplete`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24191

open scoped RealInnerProductSpace
open Computability

/-! ## Orthogonal Conjugation Action of `S_n` and Hamiltonian-Cycle Alignment -/

section PermConjAction

/-- Orthogonal conjugation action of a permutation $\sigma \in S_n$ on $\mathbb{R}^{n \times n}
$\cong \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\, n \times \mathrm{Fin}\, n)$ sending
$M \mapsto ((i, j) \mapsto M(\sigma^{-1} i, \sigma^{-1} j))$. -/
noncomputable def permConjAct {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n × Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toFun := fun M ↦ WithLp.toLp 2 fun p ↦ M.ofLp (σ⁻¹ p.1, σ⁻¹ p.2)
      map_add' := fun _ _ ↦ by ext p; rfl
      map_smul' := fun _ _ ↦ by ext p; rfl
      norm_map' := fun M ↦ by
        have hsq : ‖WithLp.toLp 2 (fun p : Fin n × Fin n ↦ M.ofLp (σ⁻¹ p.1, σ⁻¹ p.2))‖ ^ 2 =
            ‖M‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv (Equiv.prodCongr σ⁻¹ σ⁻¹) _ _ fun _ ↦ rfl
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
    { toFun := fun M ↦ WithLp.toLp 2 fun p ↦ M.ofLp (σ p.1, σ p.2)
      map_add' := fun _ _ ↦ by ext p; rfl
      map_smul' := fun _ _ ↦ by ext p; rfl }
    (by ext M p; simp)
    (by ext M p; simp)

@[simp, grind =]
theorem permConjAct_apply_ofLp {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : EuclideanSpace ℝ (Fin n × Fin n)) (p : Fin n × Fin n) :
    (permConjAct σ M).ofLp p = M.ofLp (σ⁻¹ p.1, σ⁻¹ p.2) := by
  unfold permConjAct; rfl

/-- Group homomorphism $S_n \to O(\mathbb{R}^{n \times n})$ giving conjugation by permutation
matrices. -/
noncomputable def permConjHom (n : ℕ) :
    Equiv.Perm (Fin n) →*
      (EuclideanSpace ℝ (Fin n × Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin n)) where
  toFun := permConjAct
  map_one' := by
    ext M p
    simp [permConjAct_apply_ofLp]; rfl
  map_mul' σ τ := by
    ext M p
    simp [permConjAct_apply_ofLp]; rfl

@[simp, grind =]
theorem permConjHom_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permConjHom n σ = permConjAct σ := by
  unfold permConjHom; rfl

/-- The orthogonal permutation-conjugation subgroup $G = S_n \le O(\mathbb{R}^{n \times n})$. -/
noncomputable def permConjGroup (n : ℕ) :
    Subgroup (EuclideanSpace ℝ (Fin n × Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin n)) :=
  (permConjHom n).range

theorem permConjGroup_def (n : ℕ) : permConjGroup n = (permConjHom n).range := by
  unfold permConjGroup; rfl

@[simp, grind =]
theorem mem_permConjGroup_iff {n : ℕ}
    {e : EuclideanSpace ℝ (Fin n × Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin n)} :
    e ∈ permConjGroup n ↔ ∃ σ : Equiv.Perm (Fin n), permConjAct σ = e := by
  unfold permConjGroup permConjHom; rfl

instance instFinitePermConjGroup (n : ℕ) : Finite (permConjGroup n) :=
  Set.finite_range (permConjHom n)

/-- Orbital distance under `permConjGroup n` as an infimum over `Equiv.Perm (Fin n)`. -/
theorem orbitDist_permConjGroup {n : ℕ} (A B : EuclideanSpace ℝ (Fin n × Fin n)) :
    orbitDist (permConjGroup n) A B = ⨅ σ : Equiv.Perm (Fin n), ‖A - permConjAct σ B‖ := by
  rw [orbitDist_apply]
  have hbd : BddBelow (Set.range fun g : permConjGroup n ↦
      ‖A - (g : EuclideanSpace ℝ (Fin n × Fin n) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin n × Fin n)) B‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  apply le_antisymm
  · refine le_ciInf fun σ ↦ ?_
    exact ciInf_le hbd ⟨permConjAct σ, mem_permConjGroup_iff.mpr ⟨σ, rfl⟩⟩
  · refine le_ciInf fun ⟨e, he⟩ ↦ ?_
    obtain ⟨σ, rfl⟩ := mem_permConjGroup_iff.mp he
    exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ σ

/-- Squared orbital distance under `permConjGroup n` expressed via Frobenius inner products. -/
theorem orbitDist_permConjGroup_sq {n : ℕ} (A B : EuclideanSpace ℝ (Fin n × Fin n)) :
    orbitDist (permConjGroup n) A B ^ 2 =
      ⨅ σ : Equiv.Perm (Fin n), (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * ⟪A, permConjAct σ B⟫) := by
  rw [orbitDist_sq]
  have hnorm : ∀ σ : Equiv.Perm (Fin n),
      ‖A - permConjAct σ B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * ⟪A, permConjAct σ B⟫ := by
    intro σ
    rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map]
    ring
  have hbd : BddBelow (Set.range fun g : permConjGroup n ↦
      ‖A - (g : EuclideanSpace ℝ (Fin n × Fin n) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin n × Fin n)) B‖ ^ 2) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact sq_nonneg _⟩
  apply le_antisymm
  · refine le_ciInf fun σ ↦ ?_
    rw [← hnorm σ]
    exact ciInf_le hbd ⟨permConjAct σ, mem_permConjGroup_iff.mpr ⟨σ, rfl⟩⟩
  · refine le_ciInf fun ⟨e, he⟩ ↦ ?_
    obtain ⟨σ, rfl⟩ := mem_permConjGroup_iff.mp he
    have hbdd : BddBelow (Set.range fun τ : Equiv.Perm (Fin n) ↦
        ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * ⟪A, permConjAct τ B⟫) :=
      Set.Finite.bddBelow (Set.finite_range _)
    exact (ciInf_le hbdd σ).trans_eq (hnorm σ).symm

/-- Pairwise alignment of `A` and `permConjAct σ B` (`d([A], [σ B]) = ‖A - σ B‖`) is equivalent
to `σ` attaining the orbital distance `orbitDist (permConjGroup n) A B`. -/
theorem orbitDist_permConjAct_eq_norm_sub_iff {n : ℕ}
    (A B : EuclideanSpace ℝ (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) :
    orbitDist (permConjGroup n) A (permConjAct σ B) = ‖A - permConjAct σ B‖ ↔
      ‖A - permConjAct σ B‖ = orbitDist (permConjGroup n) A B := by
  have hsmul := orbitDist_smul_right (permConjGroup n)
    ⟨permConjAct σ, mem_permConjGroup_iff.mpr ⟨σ, rfl⟩⟩ A B
  change orbitDist (permConjGroup n) A (permConjAct σ B) = orbitDist (permConjGroup n) A B at hsmul
  rw [hsmul, eq_comm]

/-- Attaining the orbital distance under `permConjGroup n` is equivalent to minimizing Euclidean
distance over all permutation conjugates `permConjAct τ B`. -/
theorem norm_sub_permConjAct_eq_orbitDist_iff {n : ℕ}
    (A B : EuclideanSpace ℝ (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) :
    ‖A - permConjAct σ B‖ = orbitDist (permConjGroup n) A B ↔
      ∀ τ : Equiv.Perm (Fin n), ‖A - permConjAct σ B‖ ≤ ‖A - permConjAct τ B‖ := by
  rw [orbitDist_permConjGroup]
  constructor
  · intro h τ
    rw [h]
    exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ τ
  · intro h
    exact le_antisymm
      (le_ciInf h)
      (ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ σ)

/-- Attaining the orbital distance under `permConjGroup n` is equivalent to maximizing the
Frobenius inner product `⟪A, permConjAct τ B⟫` over `τ : Equiv.Perm (Fin n)`. -/
theorem norm_sub_permConjAct_eq_orbitDist_iff_forall_inner_le {n : ℕ}
    (A B : EuclideanSpace ℝ (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) :
    ‖A - permConjAct σ B‖ = orbitDist (permConjGroup n) A B ↔
      ∀ τ : Equiv.Perm (Fin n), ⟪A, permConjAct τ B⟫ ≤ ⟪A, permConjAct σ B⟫ := by
  rw [norm_sub_permConjAct_eq_orbitDist_iff]
  refine forall_congr' fun τ ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  constructor <;> intro h <;> linarith

/-- Adjacency matrix of a finite simple graph `H` on `Fin n` embedded in
`EuclideanSpace ℝ (Fin n × Fin n)`. -/
noncomputable def graphAdjVec {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 fun p ↦ if H.Adj p.1 p.2 then 1 else 0

theorem graphAdjVec_def {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    graphAdjVec H = WithLp.toLp 2 fun p ↦ if H.Adj p.1 p.2 then 1 else 0 := by
  unfold graphAdjVec; rfl

@[simp, grind =]
theorem graphAdjVec_apply_ofLp {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (p : Fin n × Fin n) :
    (graphAdjVec H).ofLp p = if H.Adj p.1 p.2 then 1 else 0 := by
  unfold graphAdjVec; rfl

theorem norm_graphAdjVec_sq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    ‖graphAdjVec H‖ ^ 2 = 2 * (H.edgeFinset.card : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hdeg : ∀ i : Fin n,
      (∑ j : Fin n, ‖(graphAdjVec H).ofLp (i, j)‖ ^ 2) = (H.degree i : ℝ) := by
    intro i
    have hnf : H.neighborFinset i = Finset.univ.filter (H.Adj i) := by
      ext j; simp [SimpleGraph.mem_neighborFinset]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : H.Adj i j <;> simp [graphAdjVec_apply_ofLp, hadj]
  simp_rw [hdeg]
  exact_mod_cast H.sum_degrees_eq_twice_card_edges

private theorem cycleGraph_edgeFinset_card {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).edgeFinset.card = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h2 := (SimpleGraph.cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).degree v = 2 * (m + 3) := by
    simp [SimpleGraph.cycleGraph_degree_three_le, mul_comm]
  omega

private theorem inner_graphAdjVec_permConjAct {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (σ : Equiv.Perm (Fin n)) :
    ⟪graphAdjVec G, permConjAct σ (graphAdjVec H)⟫ =
      ∑ p : Fin n × Fin n,
        if G.Adj p.1 p.2 ∧ H.Adj (σ⁻¹ p.1) (σ⁻¹ p.2) then (1 : ℝ) else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (permConjAct σ (graphAdjVec H)).ofLp ⬝ᵥ star (graphAdjVec G).ofLp = _
  simp only [dotProduct, star_trivial, permConjAct_apply_ofLp, graphAdjVec_apply_ofLp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h1 : G.Adj p.1 p.2
  · by_cases h2 : H.Adj (σ⁻¹ p.1) (σ⁻¹ p.2)
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · simp [h1]

/-- Inner-product characterization of Hamiltonicity via permutation-conjugation alignment with
`SimpleGraph.cycleGraph n`: for $n \ge 3$, $H$ is Hamiltonian if and only if some permutation
conjugate of $A_H$ has Frobenius inner product at least $2n$ with $A_{C_n}$. -/
theorem isHamiltonian_iff_exists_inner_cycleGraph_ge {n : ℕ} (hn : 3 ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    H.IsHamiltonian ↔
      ∃ σ : Equiv.Perm (Fin n),
        2 * (n : ℝ) ≤
          ⟪graphAdjVec (SimpleGraph.cycleGraph n), permConjAct σ (graphAdjVec H)⟫ := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by rwa [hcard]), hcard,
    SimpleGraph.isContained_iff_exists_le_comap]
  have hcyc_sum : (∑ p : Fin n × Fin n,
      if (SimpleGraph.cycleGraph n).Adj p.1 p.2 then (1 : ℝ) else 0) = 2 * (n : ℝ) := by
    have hnorm := norm_graphAdjVec_sq (SimpleGraph.cycleGraph n)
    rw [cycleGraph_edgeFinset_card hn, EuclideanSpace.norm_sq_eq] at hnorm
    rw [← hnorm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hadj : (SimpleGraph.cycleGraph n).Adj p.1 p.2 <;> simp [hadj]
  constructor
  · rintro ⟨f, hle⟩
    let σ : Equiv.Perm (Fin n) :=
      (Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.2)).symm
    have hinv_eq : ∀ u : Fin n, σ⁻¹ u = f u := fun u ↦ by
      change σ.symm u = f u
      simp [σ]
    refine ⟨σ, ?_⟩
    rw [inner_graphAdjVec_permConjAct]
    have hsub : ∀ p : Fin n × Fin n,
        (if (SimpleGraph.cycleGraph n).Adj p.1 p.2 then (1 : ℝ) else 0) =
          if (SimpleGraph.cycleGraph n).Adj p.1 p.2 ∧ H.Adj (σ⁻¹ p.1) (σ⁻¹ p.2)
          then 1 else 0 := by
      intro p
      by_cases hc : (SimpleGraph.cycleGraph n).Adj p.1 p.2
      · have hH : H.Adj (σ⁻¹ p.1) (σ⁻¹ p.2) := by
          rw [hinv_eq, hinv_eq]; exact hle hc
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hc, hH⟩))]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hc h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hc h.1))]
    rw [← hcyc_sum]
    exact le_of_eq (Finset.sum_congr rfl fun p _ ↦ hsub p)
  · rintro ⟨σ, hge⟩
    rw [inner_graphAdjVec_permConjAct] at hge
    have hle_sum : ∀ p : Fin n × Fin n,
        (if (SimpleGraph.cycleGraph n).Adj p.1 p.2 ∧ H.Adj (σ⁻¹ p.1) (σ⁻¹ p.2)
          then (1 : ℝ) else 0) ≤
        if (SimpleGraph.cycleGraph n).Adj p.1 p.2 then 1 else 0 := by
      intro p
      by_cases hc : (SimpleGraph.cycleGraph n).Adj p.1 p.2
      · by_cases hH : H.Adj (σ⁻¹ p.1) (σ⁻¹ p.2)
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hc, hH⟩)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc))]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hH h.2)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc))]
          norm_num
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hc h.1)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hc h))]
    have heq_sum : (∑ p : Fin n × Fin n,
        if (SimpleGraph.cycleGraph n).Adj p.1 p.2 ∧ H.Adj (σ⁻¹ p.1) (σ⁻¹ p.2)
        then (1 : ℝ) else 0) =
        ∑ p : Fin n × Fin n,
          if (SimpleGraph.cycleGraph n).Adj p.1 p.2 then (1 : ℝ) else 0 :=
      le_antisymm (Finset.sum_le_sum fun p _ ↦ hle_sum p) (hcyc_sum ▸ hge)
    have hpt : ∀ p : Fin n × Fin n,
        (if (SimpleGraph.cycleGraph n).Adj p.1 p.2 ∧ H.Adj (σ⁻¹ p.1) (σ⁻¹ p.2)
          then (1 : ℝ) else 0) =
        if (SimpleGraph.cycleGraph n).Adj p.1 p.2 then 1 else 0 :=
      fun p ↦ (Finset.sum_eq_sum_iff_of_le (fun q _ ↦ hle_sum q)).mp heq_sum p
        (Finset.mem_univ p)
    refine ⟨σ⁻¹.toEmbedding, fun {u v} huv ↦ ?_⟩
    have hp := hpt (u, v)
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h huv))] at hp
    by_contra hnot
    change ¬ H.Adj (σ⁻¹ u) (σ⁻¹ v) at hnot
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h.2))] at hp
    norm_num at hp

/-- Orbital-distance characterization of Hamiltonicity under $S_n$ matrix conjugation: for
$n \ge 3$, $H$ is Hamiltonian if and only if
$d([A_{C_n}], [A_H])^2 \le 2 |E(H)| - 2 n$. -/
theorem isHamiltonian_iff_orbitDist_cycleGraph_sq_le {n : ℕ} (hn : 3 ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    H.IsHamiltonian ↔
      orbitDist (permConjGroup n) (graphAdjVec (SimpleGraph.cycleGraph n)) (graphAdjVec H) ^ 2 ≤
        2 * (H.edgeFinset.card : ℝ) - 2 * (n : ℝ) := by
  rw [isHamiltonian_iff_exists_inner_cycleGraph_ge hn H, orbitDist_permConjGroup_sq,
    norm_graphAdjVec_sq (SimpleGraph.cycleGraph n), norm_graphAdjVec_sq H,
    cycleGraph_edgeFinset_card hn]
  have hbdd : BddBelow (Set.range fun σ : Equiv.Perm (Fin n) ↦
      2 * (n : ℝ) + 2 * (H.edgeFinset.card : ℝ) -
        2 * ⟪graphAdjVec (SimpleGraph.cycleGraph n), permConjAct σ (graphAdjVec H)⟫) :=
    Set.Finite.bddBelow (Set.finite_range _)
  constructor
  · rintro ⟨σ, hσ⟩
    linarith [ciInf_le hbdd σ]
  · intro hinf
    obtain ⟨σ, -, hσmin⟩ := Set.exists_min_image Set.univ
      (fun σ : Equiv.Perm (Fin n) ↦
        2 * (n : ℝ) + 2 * (H.edgeFinset.card : ℝ) -
          2 * ⟪graphAdjVec (SimpleGraph.cycleGraph n), permConjAct σ (graphAdjVec H)⟫)
      Set.finite_univ ⟨1, Set.mem_univ 1⟩
    have hval : (⨅ τ : Equiv.Perm (Fin n),
        (2 * (n : ℝ) + 2 * (H.edgeFinset.card : ℝ) -
          2 * ⟪graphAdjVec (SimpleGraph.cycleGraph n), permConjAct τ (graphAdjVec H)⟫)) =
        2 * (n : ℝ) + 2 * (H.edgeFinset.card : ℝ) -
          2 * ⟪graphAdjVec (SimpleGraph.cycleGraph n), permConjAct σ (graphAdjVec H)⟫ :=
      le_antisymm (ciInf_le hbdd σ) (le_ciInf fun τ ↦ hσmin τ (Set.mem_univ τ))
    rw [hval] at hinf
    exact ⟨σ, by linarith⟩

/-- Search-to-decision reduction for pairwise alignment (aligning $A_H$ to $A_{C_n}$): if
$\sigma \in S_n$ attains the orbital distance between `graphAdjVec (SimpleGraph.cycleGraph n)`
and `graphAdjVec H` (`‖A_{C_n} - σ • A_H‖ = d([A_{C_n}], [A_H])`), then for $n \ge 3$, $H$ is
Hamiltonian if and only if $2 n \le \langle A_{C_n}, \sigma \cdot A_H \rangle_{\mathbb{R}}$. -/
theorem isHamiltonian_iff_inner_of_norm_sub_eq_orbitDist {n : ℕ} (hn : 3 ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {σ : Equiv.Perm (Fin n)}
    (hσ : ‖graphAdjVec (SimpleGraph.cycleGraph n) - permConjAct σ (graphAdjVec H)‖ =
      orbitDist (permConjGroup n) (graphAdjVec (SimpleGraph.cycleGraph n)) (graphAdjVec H)) :
    H.IsHamiltonian ↔
      2 * (n : ℝ) ≤
        ⟪graphAdjVec (SimpleGraph.cycleGraph n), permConjAct σ (graphAdjVec H)⟫ := by
  have hmax := (norm_sub_permConjAct_eq_orbitDist_iff_forall_inner_le _ _ _).mp hσ
  rw [isHamiltonian_iff_exists_inner_cycleGraph_ge hn H]
  exact ⟨fun ⟨τ, hτ⟩ ↦ hτ.trans (hmax τ), fun h ↦ ⟨σ, h⟩⟩

/-- Euclidean-distance form of the pairwise alignment reduction: if $\sigma \in S_n$ aligns
`graphAdjVec H` to `graphAdjVec (SimpleGraph.cycleGraph n)`, then for $n \ge 3$, $H$ is
Hamiltonian if and only if $\|A_{C_n} - \sigma \cdot A_H\|^2 \le 2 |E(H)| - 2 n$. -/
theorem isHamiltonian_iff_norm_sub_sq_le_of_norm_sub_eq_orbitDist {n : ℕ} (hn : 3 ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {σ : Equiv.Perm (Fin n)}
    (hσ : ‖graphAdjVec (SimpleGraph.cycleGraph n) - permConjAct σ (graphAdjVec H)‖ =
      orbitDist (permConjGroup n) (graphAdjVec (SimpleGraph.cycleGraph n)) (graphAdjVec H)) :
    H.IsHamiltonian ↔
      ‖graphAdjVec (SimpleGraph.cycleGraph n) - permConjAct σ (graphAdjVec H)‖ ^ 2 ≤
        2 * (H.edgeFinset.card : ℝ) - 2 * (n : ℝ) := by
  rw [hσ, isHamiltonian_iff_orbitDist_cycleGraph_sq_le hn H]

/-- Symmetric search-to-decision reduction aligning the $n$-cycle's adjacency matrix to that of
$H$: if $\sigma \in S_n$ satisfies $\|(\sigma \cdot A_{C_n}) - A_H\| = d([A_{C_n}], [A_H])$,
then for $n \ge 3$, $H$ is Hamiltonian if and only if
$2 n \le \langle \sigma \cdot A_{C_n}, A_H \rangle_{\mathbb{R}}$. -/
theorem isHamiltonian_iff_inner_of_align_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {σ : Equiv.Perm (Fin n)}
    (hσ : ‖permConjAct σ (graphAdjVec (SimpleGraph.cycleGraph n)) - graphAdjVec H‖ =
      orbitDist (permConjGroup n) (graphAdjVec (SimpleGraph.cycleGraph n)) (graphAdjVec H)) :
    H.IsHamiltonian ↔
      2 * (n : ℝ) ≤
        ⟪permConjAct σ (graphAdjVec (SimpleGraph.cycleGraph n)), graphAdjVec H⟫ := by
  have hinv_act : ∀ M : EuclideanSpace ℝ (Fin n × Fin n),
      (permConjAct σ).symm M = permConjAct σ⁻¹ M := fun M ↦ by
    have h1 : (permConjAct σ) (permConjAct σ⁻¹ M) = M := by
      ext q; simp only [permConjAct_apply_ofLp]
      change M.ofLp ((Equiv.symm σ⁻¹) ((Equiv.symm σ) q.1),
        (Equiv.symm σ⁻¹) ((Equiv.symm σ) q.2)) = M.ofLp q
      have heq : ∀ u : Fin n, (Equiv.symm σ⁻¹) ((Equiv.symm σ) u) = u := fun u ↦ by
        change (σ⁻¹)⁻¹ (σ⁻¹ u) = u; simp
      rw [heq q.1, heq q.2]
    exact (permConjAct σ).symm_apply_eq.mpr h1.symm
  have hnorm_eq : ‖graphAdjVec (SimpleGraph.cycleGraph n) - permConjAct σ⁻¹ (graphAdjVec H)‖ =
      ‖permConjAct σ (graphAdjVec (SimpleGraph.cycleGraph n)) - graphAdjVec H‖ := by
    rw [← (permConjAct σ).norm_map, map_sub, ← hinv_act, LinearIsometryEquiv.apply_symm_apply]
  have hinner_eq :
      ⟪permConjAct σ (graphAdjVec (SimpleGraph.cycleGraph n)), graphAdjVec H⟫ =
        ⟪graphAdjVec (SimpleGraph.cycleGraph n), permConjAct σ⁻¹ (graphAdjVec H)⟫ := by
    rw [← hinv_act, LinearIsometryEquiv.inner_map_eq_flip]
  rw [hinner_eq]
  exact isHamiltonian_iff_inner_of_norm_sub_eq_orbitDist hn H (hnorm_eq.trans hσ)

end PermConjAction

/-! ## Karp Reductions and NP-Completeness of Permutation-Conjugation Alignment -/

section PermConjComplexity

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma papp {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_eq_true_iff (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false = true ↔ G.2.Adj i j := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ x : Fin n, f x = g x.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hr : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hr, List.flatMap_map]
  exact List.flatMap_congr fun x _ ↦ h x

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ x : Fin n, f x = g x.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hr : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hr, List.map_map]
  exact List.map_congr_left fun x _ ↦ h x

/-- The Hamiltonian Cycle decision language on `SimpleGraph.FinGraph`. -/
def hamiltonianCycleLanguage : Set SimpleGraph.FinGraph :=
  {G | G.2.IsHamiltonian}

theorem hamiltonianCycleLanguage_def :
    hamiltonianCycleLanguage = {G : SimpleGraph.FinGraph | G.2.IsHamiltonian} := by
  unfold hamiltonianCycleLanguage; rfl

@[simp, grind =]
theorem mem_hamiltonianCycleLanguage_iff {G : SimpleGraph.FinGraph} :
    G ∈ hamiltonianCycleLanguage ↔ G.2.IsHamiltonian := by
  unfold hamiltonianCycleLanguage; rfl

/-- Decision instance for pairwise alignment of $\{0, 1\}$-valued $n \times n$ matrices under the
orthogonal conjugation action of $S_n$: dimension `n`, binary matrices `matA`, `matB`, and
inner-product alignment threshold `target`. -/
structure PermConjAlignInstance where
  /-- Matrix dimension $n$. -/
  size : ℕ
  /-- First binary matrix $A \in \{0, 1\}^{n \times n}$. -/
  matA : Fin size → Fin size → Bool
  /-- Second binary matrix $B \in \{0, 1\}^{n \times n}$. -/
  matB : Fin size → Fin size → Bool
  /-- Lower bound $k \in \mathbb{N}$ on
  $\max_{\sigma \in S_n} \langle A, \sigma \cdot B \rangle$. -/
  target : ℕ

/-- Embedding a binary $n \times n$ matrix into `EuclideanSpace ℝ (Fin n × Fin n)`. -/
noncomputable def boolMatVec {n : ℕ} (A : Fin n → Fin n → Bool) :
    EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 fun p ↦ if A p.1 p.2 then 1 else 0

theorem boolMatVec_def {n : ℕ} (A : Fin n → Fin n → Bool) :
    boolMatVec A = WithLp.toLp 2 fun p ↦ if A p.1 p.2 then 1 else 0 := by
  unfold boolMatVec; rfl

@[simp, grind =]
theorem boolMatVec_apply_ofLp {n : ℕ} (A : Fin n → Fin n → Bool) (p : Fin n × Fin n) :
    (boolMatVec A).ofLp p = if A p.1 p.2 then 1 else 0 := by
  unfold boolMatVec; rfl

/-- Canonical bit-and-unary encoding of `PermConjAlignInstance`, pairing the concatenated
row-major bit-strings of `matA` and `matB` (`2 * n^2` bits) with `unaryUnit target`. -/
def encodePermConjAlign (I : PermConjAlignInstance) : List (Bool ⊕ Unit) :=
  let bitsA := (List.finRange I.size).flatMap fun i ↦
    (List.finRange I.size).map fun j ↦ I.matA i j
  let bitsB := (List.finRange I.size).flatMap fun i ↦
    (List.finRange I.size).map fun j ↦ I.matB i j
  encodeProdList (id : List Bool → List Bool) unaryUnit (bitsA ++ bitsB, I.target)

theorem encodePermConjAlign_apply (I : PermConjAlignInstance) :
    encodePermConjAlign I =
      (((List.finRange I.size).flatMap fun i ↦ (List.finRange I.size).map fun j ↦ I.matA i j) ++
       ((List.finRange I.size).flatMap fun i ↦
          (List.finRange I.size).map fun j ↦ I.matB i j)).map Sum.inl ++
        (unaryUnit I.target).map Sum.inr := by
  unfold encodePermConjAlign
  exact encodeProdList_apply (id : List Bool → List Bool) unaryUnit _ I.target

theorem encodePermConjAlign_injective : Function.Injective encodePermConjAlign := by
  intro I₁ I₂ h
  have hbits :
      ((List.finRange I₁.size).flatMap fun i ↦
        (List.finRange I₁.size).map fun j ↦ I₁.matA i j) ++
      ((List.finRange I₁.size).flatMap fun i ↦
        (List.finRange I₁.size).map fun j ↦ I₁.matB i j) =
      ((List.finRange I₂.size).flatMap fun i ↦
        (List.finRange I₂.size).map fun j ↦ I₂.matA i j) ++
      ((List.finRange I₂.size).flatMap fun i ↦
        (List.finRange I₂.size).map fun j ↦ I₂.matB i j) := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodePermConjAlign_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hk : I₁.target = I₂.target := by
    have hflt := congrArg (fun l : List (Bool ⊕ Unit) ↦ (l.filterMap Sum.getRight?).length) h
    simpa [encodePermConjAlign_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hlen := congrArg List.length hbits
  simp only [List.length_append, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul] at hlen
  have hsq : I₁.size * I₁.size = I₂.size * I₂.size := by omega
  have hsz : I₁.size = I₂.size := by
    have := congrArg Nat.sqrt hsq
    simpa [Nat.sqrt_eq] using this
  rcases I₁ with ⟨n₁, A₁, B₁, k₁⟩
  rcases I₂ with ⟨n₂, A₂, B₂, k₂⟩
  dsimp only at hsz hk hbits
  subst hsz; subst hk
  have hlenA :
      ((List.finRange n₁).flatMap fun i ↦ (List.finRange n₁).map fun j ↦ A₁ i j).length =
      ((List.finRange n₁).flatMap fun i ↦ (List.finRange n₁).map fun j ↦ A₂ i j).length := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate]
  obtain ⟨hA_eq, hB_eq⟩ := List.append_inj hbits hlenA
  congr 1
  · funext i j
    have hg := congrArg (fun L : List Bool ↦ L[i.1 * n₁ + j.1]?) hA_eq
    rw [getElem?_flatMap_const (m := n₁) (fun _ ↦ by simp) _ i.1 j.1 j.2,
      getElem?_flatMap_const (m := n₁) (fun _ ↦ by simp) _ i.1 j.1 j.2] at hg
    simpa [i.2, j.2] using hg
  · funext i j
    have hg := congrArg (fun L : List Bool ↦ L[i.1 * n₁ + j.1]?) hB_eq
    rw [getElem?_flatMap_const (m := n₁) (fun _ ↦ by simp) _ i.1 j.1 j.2,
      getElem?_flatMap_const (m := n₁) (fun _ ↦ by simp) _ i.1 j.1 j.2] at hg
    simpa [i.2, j.2] using hg

/-- Decision language for pairwise alignment under $S_n$ matrix conjugation: pairs `(A, B)` whose
squared orbital distance under `permConjGroup n` is at most `‖A‖^2 + ‖B‖^2 - 2 * k` (equivalently
`∃ σ : Equiv.Perm (Fin n), (k : ℝ) ≤ ⟪boolMatVec A, permConjAct σ (boolMatVec B)⟫`). -/
def permConjAlignLanguage : Set PermConjAlignInstance :=
  {I | orbitDist (permConjGroup I.size) (boolMatVec I.matA) (boolMatVec I.matB) ^ 2 ≤
    ‖boolMatVec I.matA‖ ^ 2 + ‖boolMatVec I.matB‖ ^ 2 - 2 * (I.target : ℝ)}

theorem permConjAlignLanguage_def :
    permConjAlignLanguage =
      {I | orbitDist (permConjGroup I.size) (boolMatVec I.matA) (boolMatVec I.matB) ^ 2 ≤
        ‖boolMatVec I.matA‖ ^ 2 + ‖boolMatVec I.matB‖ ^ 2 - 2 * (I.target : ℝ)} := by
  unfold permConjAlignLanguage; rfl

@[simp, grind =]
theorem mem_permConjAlignLanguage_iff {I : PermConjAlignInstance} :
    I ∈ permConjAlignLanguage ↔
      orbitDist (permConjGroup I.size) (boolMatVec I.matA) (boolMatVec I.matB) ^ 2 ≤
        ‖boolMatVec I.matA‖ ^ 2 + ‖boolMatVec I.matB‖ ^ 2 - 2 * (I.target : ℝ) := by
  unfold permConjAlignLanguage; rfl

theorem mem_permConjAlignLanguage_iff_exists_inner (I : PermConjAlignInstance) :
    I ∈ permConjAlignLanguage ↔
      ∃ σ : Equiv.Perm (Fin I.size),
        (I.target : ℝ) ≤ ⟪boolMatVec I.matA, permConjAct σ (boolMatVec I.matB)⟫ := by
  rw [mem_permConjAlignLanguage_iff, orbitDist_permConjGroup_sq]
  have hbdd : BddBelow (Set.range fun σ : Equiv.Perm (Fin I.size) ↦
      ‖boolMatVec I.matA‖ ^ 2 + ‖boolMatVec I.matB‖ ^ 2 -
        2 * ⟪boolMatVec I.matA, permConjAct σ (boolMatVec I.matB)⟫) :=
    Set.Finite.bddBelow (Set.finite_range _)
  constructor
  · intro hinf
    obtain ⟨σ, -, hσmin⟩ := Set.exists_min_image Set.univ
      (fun σ : Equiv.Perm (Fin I.size) ↦
        ‖boolMatVec I.matA‖ ^ 2 + ‖boolMatVec I.matB‖ ^ 2 -
          2 * ⟪boolMatVec I.matA, permConjAct σ (boolMatVec I.matB)⟫)
      Set.finite_univ ⟨1, Set.mem_univ 1⟩
    have hval : (⨅ τ : Equiv.Perm (Fin I.size),
        (‖boolMatVec I.matA‖ ^ 2 + ‖boolMatVec I.matB‖ ^ 2 -
          2 * ⟪boolMatVec I.matA, permConjAct τ (boolMatVec I.matB)⟫)) =
        ‖boolMatVec I.matA‖ ^ 2 + ‖boolMatVec I.matB‖ ^ 2 -
          2 * ⟪boolMatVec I.matA, permConjAct σ (boolMatVec I.matB)⟫ :=
      le_antisymm (ciInf_le hbdd σ) (le_ciInf fun τ ↦ hσmin τ (Set.mem_univ τ))
    rw [hval] at hinf
    exact ⟨σ, by linarith⟩
  · rintro ⟨σ, hσ⟩
    linarith [ciInf_le hbdd σ]

theorem mem_permConjAlignLanguage_iff_exists_perm_card (I : PermConjAlignInstance) :
    I ∈ permConjAlignLanguage ↔
      ∃ σ : Equiv.Perm (Fin I.size),
        I.target ≤ ((Finset.univ : Finset (Fin I.size × Fin I.size)).filter
          fun p ↦ I.matA p.1 p.2 = true ∧ I.matB (σ p.1) (σ p.2) = true).card := by
  rw [mem_permConjAlignLanguage_iff_exists_inner]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ⁻¹, ?_⟩
    have hinner : ⟪boolMatVec I.matA, permConjAct σ (boolMatVec I.matB)⟫ =
        (((Finset.univ : Finset (Fin I.size × Fin I.size)).filter
          fun p ↦ I.matA p.1 p.2 = true ∧ I.matB (σ⁻¹ p.1) (σ⁻¹ p.2) = true).card : ℝ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (permConjAct σ (boolMatVec I.matB)).ofLp ⬝ᵥ star (boolMatVec I.matA).ofLp = _
      simp only [dotProduct, star_trivial, permConjAct_apply_ofLp, boolMatVec_apply_ofLp,
        Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      cases I.matA p.1 p.2 <;> cases I.matB (σ⁻¹ p.1) (σ⁻¹ p.2) <;> simp
    rw [hinner] at hσ
    exact_mod_cast hσ
  · rintro ⟨σ, hσ⟩
    refine ⟨σ⁻¹, ?_⟩
    have hinner : ⟪boolMatVec I.matA, permConjAct σ⁻¹ (boolMatVec I.matB)⟫ =
        (((Finset.univ : Finset (Fin I.size × Fin I.size)).filter
          fun p ↦ I.matA p.1 p.2 = true ∧ I.matB (σ p.1) (σ p.2) = true).card : ℝ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (permConjAct σ⁻¹ (boolMatVec I.matB)).ofLp ⬝ᵥ star (boolMatVec I.matA).ofLp = _
      simp only [dotProduct, star_trivial, permConjAct_apply_ofLp, inv_inv, boolMatVec_apply_ofLp,
        Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      cases I.matA p.1 p.2 <;> cases I.matB (σ p.1) (σ p.2) <;> simp
    rw [hinner]
    exact_mod_cast hσ

/-- Fixed positive `PermConjAlignInstance` (`target = 0`). -/
def yesWitnessPermConjAlign : PermConjAlignInstance where
  size := 1
  matA := fun _ _ ↦ false
  matB := fun _ _ ↦ false
  target := 0

/-- Fixed negative `PermConjAlignInstance` (zero matrices with `target = 1`). -/
def noWitnessPermConjAlign : PermConjAlignInstance where
  size := 1
  matA := fun _ _ ↦ false
  matB := fun _ _ ↦ false
  target := 1

theorem yesWitnessPermConjAlign_mem : yesWitnessPermConjAlign ∈ permConjAlignLanguage := by
  rw [mem_permConjAlignLanguage_iff_exists_perm_card]
  exact ⟨1, Nat.zero_le _⟩

theorem noWitnessPermConjAlign_not_mem : noWitnessPermConjAlign ∉ permConjAlignLanguage := by
  rw [mem_permConjAlignLanguage_iff_exists_perm_card]
  rintro ⟨σ, h⟩
  have hzero : ((Finset.univ : Finset (Fin 1 × Fin 1)).filter fun p ↦
      noWitnessPermConjAlign.matA p.1 p.2 = true ∧
      noWitnessPermConjAlign.matB (σ p.1) (σ p.2) = true).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _
    simp [noWitnessPermConjAlign]
  have htarget : noWitnessPermConjAlign.target = 1 := rfl
  change noWitnessPermConjAlign.target ≤ ((Finset.univ : Finset (Fin 1 × Fin 1)).filter fun p ↦
    noWitnessPermConjAlign.matA p.1 p.2 = true ∧
    noWitnessPermConjAlign.matB (σ p.1) (σ p.2) = true).card at h
  omega

theorem exists_mem_and_not_mem_permConjAlignLanguage :
    ∃ I₁ I₂ : PermConjAlignInstance,
      I₁ ∈ permConjAlignLanguage ∧ I₂ ∉ permConjAlignLanguage :=
  ⟨yesWitnessPermConjAlign, noWitnessPermConjAlign,
    yesWitnessPermConjAlign_mem, noWitnessPermConjAlign_not_mem⟩

/-- Polynomial-time Karp reduction from `hamiltonianCycleLanguage` to `permConjAlignLanguage`
by aligning the $n$-cycle adjacency matrix to the graph's adjacency matrix (`n ≥ 3`), with direct
constant witnesses for `n < 3` (where `SimpleGraph.IsHamiltonian` holds iff `n = 1`). -/
noncomputable def hamiltonianCycleToPermConjAlign (G : SimpleGraph.FinGraph) :
    PermConjAlignInstance :=
  if 3 ≤ G.1 then
    { size := G.1
      matA := fun i j ↦ decide ((SimpleGraph.cycleGraph G.1).Adj i j)
      matB := fun i j ↦
        let _ := Classical.decRel G.2.Adj
        decide (G.2.Adj i j)
      target := 2 * G.1 }
  else if G.1 = 1 then yesWitnessPermConjAlign else noWitnessPermConjAlign

theorem hamiltonianCycleToPermConjAlign_mem_iff (G : SimpleGraph.FinGraph) :
    hamiltonianCycleToPermConjAlign G ∈ permConjAlignLanguage ↔
      G ∈ hamiltonianCycleLanguage := by
  rcases G with ⟨n, H⟩
  let _ := Classical.decRel H.Adj
  rw [mem_hamiltonianCycleLanguage_iff]
  dsimp only [hamiltonianCycleToPermConjAlign]
  by_cases hn3 : 3 ≤ n
  · simp only [hn3, ↓reduceIte]
    rw [mem_permConjAlignLanguage_iff_exists_inner,
      isHamiltonian_iff_exists_inner_cycleGraph_ge hn3]
    have hA : boolMatVec (fun i j : Fin n ↦ decide ((SimpleGraph.cycleGraph n).Adj i j)) =
        graphAdjVec (SimpleGraph.cycleGraph n) := by
      ext p; by_cases h : (SimpleGraph.cycleGraph n).Adj p.1 p.2 <;> simp [h]
    have hB : boolMatVec (fun i j : Fin n ↦
        let _ := Classical.decRel H.Adj; decide (H.Adj i j)) = graphAdjVec H := by
      ext p; by_cases h : H.Adj p.1 p.2 <;> simp [h]
    dsimp only
    rw [hA, hB]
    simp
  · by_cases hn1 : n = 1
    · subst hn1
      simp only [hn3, ↓reduceIte, yesWitnessPermConjAlign_mem, true_iff]
      exact @SimpleGraph.IsHamiltonian.of_card_eq_one (Fin 1) _ H _ (Fintype.card_fin 1)
    · simp only [hn3, hn1, ↓reduceIte, noWitnessPermConjAlign_not_mem, false_iff]
      have hn02 : n = 0 ∨ n = 2 := by omega
      rcases hn02 with rfl | rfl
      · exact @SimpleGraph.not_isHamiltonian_of_isEmpty (Fin 0) _ H _ _
      · exact @SimpleGraph.not_isHamiltonian_of_card_eq_two (Fin 2) _ H _ (Fintype.card_fin 2)

private lemma cycleGraph_adj_decide_eq {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    decide ((SimpleGraph.cycleGraph n).Adj i j) =
      (decide ((i.1 + 1) % n = j.1) || decide ((j.1 + 1) % n = i.1)) := by
  have h1 : ∀ a b : Fin n, (a - b).val = 1 ↔ (b.1 + 1) % n = a.1 := by
    intro a b
    rw [Fin.val_sub]
    constructor
    · intro h
      have hmod : (b.1 + 1) % n = (b.1 + (n - b.1 + a.1)) % n := by
        rw [Nat.add_mod, ← h, Nat.mod_mod_of_dvd _ (dvd_refl n), ← Nat.add_mod]
      rw [show b.1 + (n - b.1 + a.1) = n + a.1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt a.2] at hmod
      exact hmod
    · intro h
      have hmod : (n - b.1 + a.1) % n = (n - b.1 + (b.1 + 1)) % n := by
        rw [Nat.add_mod, ← h, Nat.mod_mod_of_dvd _ (dvd_refl n), ← Nat.add_mod]
      rw [show n - b.1 + (b.1 + 1) = n + 1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : 1 < n)] at hmod
      exact hmod
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, SimpleGraph.cycleGraph_adj', Bool.or_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, h1 i j, h1 j i, or_comm]

/-- Polynomial-time computability of `hamiltonianCycleToPermConjAlign`. -/
theorem computableInPolyTime_hamiltonianCycleToPermConjAlign :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodePermConjAlign
      hamiltonianCycleToPermConjAlign := by
  have hbits : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun G : SimpleGraph.FinGraph ↦ G.1) :=
    ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
        dsimp only [Function.comp_apply]
        rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  let enc1 := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ p.1.1.1) := pfst.comp (pfst.comp hn)
  have hi2 : ComputableInPolyTime enc2 unaryUnit
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ p.1.2) := pfst.comp psnd
  have hj2 : ComputableInPolyTime enc2 unaryUnit
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ p.2) := psnd
  have hcycEdge := (peq (pmod (padd hi2 (pconst 1)) hn2) hj2).or
    (peq (pmod (padd hj2 (pconst 1)) hn2) hi2)
  have hcycRow := (pfst.comp hn).build_bool_list hcycEdge
  have hcycBits := hn.build_flatMap_bool hcycRow
  have hmainProd : ComputableInPolyTime SimpleGraph.encodeFinGraph
      (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (fun G : SimpleGraph.FinGraph ↦
        (((List.range G.1).flatMap fun i ↦ (List.range G.1).map fun j ↦
            decide ((i + 1) % G.1 = j) || decide ((j + 1) % G.1 = i)) ++
          SimpleGraph.encodeFinGraph G, 2 * G.1)) :=
    (papp hcycBits hbits).prodMk (pmul (pconst 2) hn)
  have hmain : ComputableInPolyTime SimpleGraph.encodeFinGraph
      (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun G : SimpleGraph.FinGraph ↦
        ((((List.range G.1).flatMap fun i ↦ (List.range G.1).map fun j ↦
            decide ((i + 1) % G.1 = j) || decide ((j + 1) % G.1 = i)) ++
          SimpleGraph.encodeFinGraph G).map Sum.inl ++ (unaryUnit (2 * G.1)).map Sum.inr)) := by
    rcases computableInPolyTime_iff.mp hmainProd with ⟨M⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
         time := M.time, outputsFun := fun G ↦ by
           simpa [encodeProdList_apply] using M.outputsFun G }⟩
  have hall := ComputableInPolyTime.ite (ple (pconst 3) hn) hmain
    (ComputableInPolyTime.ite (peq hn (pconst 1))
      (pconst (encodePermConjAlign yesWitnessPermConjAlign))
      (pconst (encodePermConjAlign noWitnessPermConjAlign)))
  refine hall.of_encode_eq fun G ↦ ?_
  dsimp only [hamiltonianCycleToPermConjAlign]
  by_cases hn3 : 3 ≤ G.1
  · simp only [hn3, decide_true, ↓reduceIte]
    rw [encodePermConjAlign_apply]
    congr 2; congr 1
    exact flatMap_finRange_eq_range G.1 _ _ fun i ↦
      map_finRange_eq_range G.1 _ _ fun j ↦ cycleGraph_adj_decide_eq hn3 i j
  · by_cases hn1 : G.1 = 1 <;> simp [hn3, hn1]

/-- Polynomial-time many-one reduction from `hamiltonianCycleLanguage` to
`permConjAlignLanguage`. -/
theorem polyTimeManyOneReducible_hamiltonianCycle_permConjAlign :
    PolyTimeManyOneReducible SimpleGraph.encodeFinGraph encodePermConjAlign
      hamiltonianCycleLanguage permConjAlignLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨hamiltonianCycleToPermConjAlign, computableInPolyTime_hamiltonianCycleToPermConjAlign,
      fun G ↦ (hamiltonianCycleToPermConjAlign_mem_iff G).symm⟩

/-- Polynomial-time Karp reduction from `Computability.independentSetLanguage` to
`permConjAlignLanguage`: for `(⟨n, G⟩, k)` with `k ≤ n`, aligns the hollow $k \times k$ top-left
block $A_{i,j} = \mathbf{1}_{i < k \wedge j < k \wedge i \ne j}$ to the complement adjacency
matrix $B_{u,v} = \mathbf{1}_{u \ne v \wedge \neg G.\mathrm{Adj}\, u\, v}$ with target
$k(k - 1)$. -/
noncomputable def independentSetToPermConjAlign (I : IndependentSetInstance) :
    PermConjAlignInstance :=
  if I.2 ≤ I.1.1 then
    { size := I.1.1
      matA := fun i j ↦ decide (i.1 < I.2 ∧ j.1 < I.2 ∧ i.1 ≠ j.1)
      matB := fun u v ↦
        let _ := Classical.decRel I.1.2.Adj
        decide (u.1 ≠ v.1 ∧ ¬ I.1.2.Adj u v)
      target := I.2 * (I.2 - 1) }
  else noWitnessPermConjAlign

theorem independentSetToPermConjAlign_mem_iff (I : IndependentSetInstance) :
    independentSetToPermConjAlign I ∈ permConjAlignLanguage ↔ I ∈ independentSetLanguage := by
  rcases I with ⟨⟨n, G⟩, k⟩
  let _ := Classical.decRel G.Adj
  rw [Computability.mem_independentSetLanguage_iff]
  dsimp only [independentSetToPermConjAlign]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]
    rw [mem_permConjAlignLanguage_iff_exists_perm_card]
    dsimp only
    let blk : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p ↦ p.1.1 < k ∧ p.2.1 < k ∧ p.1.1 ≠ p.2.1
    have hfk : (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
      have hcard : (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card =
          (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij
          (fun (i : Fin n) hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
          (fun _ _ ↦ Finset.mem_univ _) ?_
          (fun b _ ↦ ⟨⟨b.1, lt_of_lt_of_le b.2 hkn⟩, by simp [b.2], rfl⟩)
        intro i₁ _ i₂ _ h
        exact Fin.ext (Fin.mk.inj h)
      simpa using hcard
    have hblk_card : blk.card = k * (k - 1) := by
      have h1 : blk.card = ((Finset.univ.filter fun i : Fin n ↦ i.1 < k).offDiag).card := by
        congr 1; ext ⟨i, j⟩
        simp [blk, Finset.mem_offDiag, Fin.ext_iff]
      rw [h1, Finset.offDiag_card, hfk, Nat.mul_sub_left_distrib, mul_one]
    constructor
    · rintro ⟨σ, hσ⟩
      have hsub : (Finset.univ.filter fun p : Fin n × Fin n ↦
          decide (p.1.1 < k ∧ p.2.1 < k ∧ p.1.1 ≠ p.2.1) = true ∧
          decide ((σ p.1).1 ≠ (σ p.2).1 ∧ ¬ G.Adj (σ p.1) (σ p.2)) = true) ⊆ blk := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hp
        simpa [blk] using hp.1
      have heq_set : (Finset.univ.filter fun p : Fin n × Fin n ↦
          decide (p.1.1 < k ∧ p.2.1 < k ∧ p.1.1 ≠ p.2.1) = true ∧
          decide ((σ p.1).1 ≠ (σ p.2).1 ∧ ¬ G.Adj (σ p.1) (σ p.2)) = true) = blk :=
        Finset.eq_of_subset_of_card_le hsub (hblk_card.symm ▸ hσ)
      let s : Finset (Fin n) := (Finset.univ.filter fun i : Fin n ↦ i.1 < k).image σ
      refine ⟨s, ⟨?_, ?_⟩⟩
      · intro u hu v hv huv
        simp only [Finset.mem_coe, s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hu hv
        rcases hu with ⟨i, hi, rfl⟩
        rcases hv with ⟨j, hj, rfl⟩
        have hij : i.1 ≠ j.1 := fun h ↦ huv (congrArg σ (Fin.ext h))
        have hmem : (i, j) ∈ blk := by simp [blk, hi, hj, hij]
        rw [← heq_set] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hmem
        exact hmem.2.2
      · rw [Finset.card_image_of_injective _ σ.injective, hfk]
    · rintro ⟨s, hs_indep, hs_card⟩
      let S₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
      have hc1 : S₀.card = s.card := hfk.trans hs_card.symm
      have hc2 : S₀ᶜ.card = sᶜ.card := by
        have h1 := Finset.card_add_card_compl S₀
        have h2 := Finset.card_add_card_compl s
        omega
      let e1 : {x : Fin n // x ∈ S₀} ≃ {x : Fin n // x ∈ s} :=
        Fintype.equivOfCardEq (by simp [hc1])
      let e2 : {x : Fin n // x ∉ S₀} ≃ {x : Fin n // x ∉ s} :=
        Fintype.equivOfCardEq (by
          rw [Fintype.card_subtype_compl (fun x : Fin n ↦ x ∈ S₀),
            Fintype.card_subtype_compl (fun x : Fin n ↦ x ∈ s)]
          have h1 := Fintype.card_coe S₀
          have h2 := Fintype.card_coe s
          have hc_eq : Fintype.card {x : Fin n // x ∈ S₀} = Fintype.card {x : Fin n // x ∈ s} := by
            rw [h1, h2, hc1]
          omega)
      let σ : Equiv.Perm (Fin n) :=
        (Equiv.sumCompl (· ∈ S₀)).symm.trans
          ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ s)))
      have hσ_mem : ∀ i : Fin n, i.1 < k → σ i ∈ s := by
        intro i hi
        have hiS : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        change (Equiv.sumCompl (· ∈ s))
          ((Equiv.sumCongr e1 e2) ((Equiv.sumCompl (· ∈ S₀)).symm i)) ∈ s
        have hsymm : (Equiv.sumCompl (· ∈ S₀)).symm i = Sum.inl ⟨i, hiS⟩ :=
          (Equiv.sumCompl (· ∈ S₀)).injective (by simp)
        rw [hsymm]
        exact (e1 ⟨i, hiS⟩).2
      refine ⟨σ, ?_⟩
      rw [← hblk_card]
      refine Finset.card_le_card fun p hp ↦ ?_
      simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      refine ⟨hp, ?_, ?_⟩
      · intro heq; exact hp.2.2 (congrArg Fin.val (σ.injective (Fin.ext heq)))
      · exact hs_indep (hσ_mem p.1 hp.1) (hσ_mem p.2 hp.2.1)
          (fun heq ↦ hp.2.2 (congrArg Fin.val (σ.injective heq)))
  · simp only [hkn, ↓reduceIte, noWitnessPermConjAlign_not_mem, false_iff]
    rintro ⟨s, _, hcard⟩
    have hle : s.card ≤ n := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
    omega

/-- Polynomial-time computability of `independentSetToPermConjAlign`. -/
theorem computableInPolyTime_independentSetToPermConjAlign :
    ComputableInPolyTime encodeIndependentSet encodePermConjAlign
      independentSetToPermConjAlign := by
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun I : IndependentSetInstance ↦ SimpleGraph.encodeFinGraph I.1) :=
    computableInPolyTime_graph_independentSet.comp hbits0
  have hn : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ I.1.1) := computableInPolyTime_numVertices_independentSet
  have hk : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ I.2) := computableInPolyTime_target_independentSet
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun p : (IndependentSetInstance × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph p.1.1.1) :=
    pfst.comp (pfst.comp hbits)
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun p : (IndependentSetInstance × ℕ) × ℕ ↦ p.1.1.1.1) := pfst.comp (pfst.comp hn)
  have hk2 : ComputableInPolyTime enc2 unaryUnit
      (fun p : (IndependentSetInstance × ℕ) × ℕ ↦ p.1.1.2) := pfst.comp (pfst.comp hk)
  have hi2 : ComputableInPolyTime enc2 unaryUnit
      (fun p : (IndependentSetInstance × ℕ) × ℕ ↦ p.1.2) := pfst.comp psnd
  have hj2 : ComputableInPolyTime enc2 unaryUnit
      (fun p : (IndependentSetInstance × ℕ) × ℕ ↦ p.2) := psnd
  have hAentry := ((plt hi2 hk2).and (plt hj2 hk2)).and (peq hi2 hj2).not
  have hBentry := (peq hi2 hj2).not.and (pgetD hbits2 (padd (pmul hi2 hn2) hj2)).not
  have hAbits := hn.build_flatMap_bool ((pfst.comp hn).build_bool_list hAentry)
  have hBbits := hn.build_flatMap_bool ((pfst.comp hn).build_bool_list hBentry)
  have htarget := pmul hk (psub hk (pconst 1))
  have hmainProd := (papp hAbits hBbits).prodMk htarget
  have hmain : ComputableInPolyTime encodeIndependentSet
      (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun I : IndependentSetInstance ↦
        ((((List.range I.1.1).flatMap fun i ↦ (List.range I.1.1).map fun j ↦
            decide (i < I.2) && decide (j < I.2) && !decide (i = j)) ++
          ((List.range I.1.1).flatMap fun i ↦ (List.range I.1.1).map fun j ↦
            !decide (i = j) &&
              !(SimpleGraph.encodeFinGraph I.1).getD (i * I.1.1 + j) false)).map
          Sum.inl ++ (unaryUnit (I.2 * (I.2 - 1))).map Sum.inr)) := by
    rcases computableInPolyTime_iff.mp hmainProd with ⟨M⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
         time := M.time, outputsFun := fun I ↦ by
           simpa [encodeProdList_apply] using M.outputsFun I }⟩
  have hall := ComputableInPolyTime.ite (ple hk hn) hmain
    (pconst (encodePermConjAlign noWitnessPermConjAlign))
  refine hall.of_encode_eq fun I ↦ ?_
  dsimp only [independentSetToPermConjAlign]
  by_cases hkn : I.2 ≤ I.1.1
  · simp only [hkn, decide_true, ↓reduceIte]
    rw [encodePermConjAlign_apply]
    congr 2; congr 1
    · refine flatMap_finRange_eq_range I.1.1 _ _ fun i ↦
        map_finRange_eq_range I.1.1 _ _ fun j ↦ by
          apply Bool.eq_iff_iff.mpr; simp [and_assoc]
    · refine flatMap_finRange_eq_range I.1.1 _ _ fun i ↦
        map_finRange_eq_range I.1.1 _ _ fun j ↦ by
          have hget : (SimpleGraph.encodeFinGraph I.1).getD (i.1 * I.1.1 + j.1) false = true ↔
              I.1.2.Adj i j := encodeFinGraph_getD_eq_true_iff I.1 i j
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
            Bool.eq_false_iff]
          constructor
          · rintro ⟨hne, hadj⟩
            exact ⟨fun hdec ↦ hne (of_decide_eq_true hdec), fun htr ↦ hadj (hget.mp htr)⟩
          · rintro ⟨hne, hnt⟩
            exact ⟨fun heq ↦ hne (decide_eq_true heq), fun hadj ↦ hnt (hget.mpr hadj)⟩
  · simp [hkn]

/-- Polynomial-time many-one reduction from `Computability.independentSetLanguage` to
`permConjAlignLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_permConjAlign :
    PolyTimeManyOneReducible encodeIndependentSet encodePermConjAlign
      independentSetLanguage permConjAlignLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToPermConjAlign, computableInPolyTime_independentSetToPermConjAlign,
      fun I ↦ (independentSetToPermConjAlign_mem_iff I).symm⟩

/-- Unconditional $\mathsf{NP}$-hardness of pairwise alignment under $S_n$ matrix conjugation
(`permConjAlignLanguage`) under `encodePermConjAlign`. -/
theorem permConjAlignLanguage_isNPHard :
    IsNPHard encodePermConjAlign permConjAlignLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_permConjAlign)

/-- Membership of `permConjAlignLanguage` in `Computability.InNP encodePermConjAlign`: a witness
bit-string encodes the permutation matrix $P \in \{0, 1\}^{n \times n}$ of $\sigma \in S_n$ and
the verifier checks bijectivity and the alignment inner-product bound in polynomial time. -/
theorem permConjAlignLanguage_inNP :
    InNP encodePermConjAlign permConjAlignLanguage := by
  let enc := encodeProdList encodePermConjAlign (id : List Bool → List Bool)
  have hbitsI : ComputableInPolyTime encodePermConjAlign (id : List Bool → List Bool)
      (fun I : PermConjAlignInstance ↦
        ((List.finRange I.size).flatMap fun i ↦
          (List.finRange I.size).map fun j ↦ I.matA i j) ++
        ((List.finRange I.size).flatMap fun i ↦
          (List.finRange I.size).map fun j ↦ I.matB i j)) := by
    refine (computableInPolyTime_filterMap (Sum.getLeft? : Bool ⊕ Unit → Option Bool)).reencode
      fun I ↦ ?_
    simp [encodePermConjAlign_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def]
  have hkI_list : ComputableInPolyTime encodePermConjAlign (id : List Unit → List Unit)
      (fun I : PermConjAlignInstance ↦ unaryUnit I.target) := by
    refine (computableInPolyTime_filterMap (Sum.getRight? : Bool ⊕ Unit → Option Unit)).reencode
      fun I ↦ ?_
    simp [encodePermConjAlign_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def]
  have hkI : ComputableInPolyTime encodePermConjAlign unaryUnit
      (fun I : PermConjAlignInstance ↦ I.target) :=
    (hkI_list.comp (computableInPolyTime_length (id : List Unit → List Unit))).of_eq fun I ↦ by
      simp
  have hnI : ComputableInPolyTime encodePermConjAlign unaryUnit
      (fun I : PermConjAlignInstance ↦ I.size) :=
    ((pdiv (hbitsI.comp (computableInPolyTime_length (id : List Bool → List Bool)))
      (pconst 2)).comp computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
        dsimp only [Function.comp_apply]
        have hlen : (((List.finRange I.size).flatMap fun i ↦
              (List.finRange I.size).map fun j ↦ I.matA i j) ++
            ((List.finRange I.size).flatMap fun i ↦
              (List.finRange I.size).map fun j ↦ I.matB i j)).length =
            2 * (I.size * I.size) := by
          simp [List.length_flatMap, List.map_const', List.sum_replicate, two_mul]
        change ((((List.finRange I.size).flatMap fun i ↦
              (List.finRange I.size).map fun j ↦ I.matA i j) ++
            ((List.finRange I.size).flatMap fun i ↦
              (List.finRange I.size).map fun j ↦ I.matB i j)).length / 2).sqrt = I.size
        rw [hlen, Nat.mul_div_cancel_left _ (by omega : 0 < 2), Nat.sqrt_eq]
  have hbits := (pfst (ea := encodePermConjAlign) (eb := (id : List Bool → List Bool))).comp hbitsI
  have hk := (pfst (ea := encodePermConjAlign) (eb := (id : List Bool → List Bool))).comp hkI
  have hn := (pfst (ea := encodePermConjAlign) (eb := (id : List Bool → List Bool))).comp hnI
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : PermConjAlignInstance × List Bool ↦ p.2) :=
    psnd (ea := encodePermConjAlign) (eb := (id : List Bool → List Bool))
  have hn1 := (pfst (ea := enc) (eb := unaryUnit)).comp hn
  have hw1 := (pfst (ea := enc) (eb := unaryUnit)).comp hw
  have hn2 := (pfst (ea := encodeProdList enc unaryUnit) (eb := unaryUnit)).comp hn1
  have hw2 := (pfst (ea := encodeProdList enc unaryUnit) (eb := unaryUnit)).comp hw1
  have hrowSum := hn1.count_lt (pgetD hw2 (padd (pmul (pfst.comp psnd) hn2) psnd))
  have hcolSum := hn1.count_lt (pgetD hw2 (padd (pmul psnd hn2) (pfst.comp psnd)))
  have hpermOk :=
    (hn.forall_lt (peq hrowSum (pconst 1))).and (hn.forall_lt (peq hcolSum (pconst 1)))
  let encQ := encodeProdList enc unaryUnit
  let encQ1 := encodeProdList encQ unaryUnit
  let encQ2 := encodeProdList encQ1 unaryUnit
  have hnQ := (pfst (ea := enc) (eb := unaryUnit)).comp hn
  have hbitsQ := (pfst (ea := enc) (eb := unaryUnit)).comp hbits
  have hwQ := (pfst (ea := enc) (eb := unaryUnit)).comp hw
  have hqQ : ComputableInPolyTime encQ unaryUnit
      (fun p : (PermConjAlignInstance × List Bool) × ℕ ↦ p.2) := psnd
  have hiQ := pdiv hqQ hnQ
  have hjQ := pmod hqQ hnQ
  have hAentryQ := pgetD hbitsQ hqQ
  have hnQ2 := (pfst (ea := encQ1) (eb := unaryUnit)).comp
    ((pfst (ea := encQ) (eb := unaryUnit)).comp hnQ)
  have hbitsQ2 := (pfst (ea := encQ1) (eb := unaryUnit)).comp
    ((pfst (ea := encQ) (eb := unaryUnit)).comp hbitsQ)
  have hwQ2 := (pfst (ea := encQ1) (eb := unaryUnit)).comp
    ((pfst (ea := encQ) (eb := unaryUnit)).comp hwQ)
  have hiQ2 := (pfst (ea := encQ1) (eb := unaryUnit)).comp
    ((pfst (ea := encQ) (eb := unaryUnit)).comp hiQ)
  have hjQ2 := (pfst (ea := encQ1) (eb := unaryUnit)).comp
    ((pfst (ea := encQ) (eb := unaryUnit)).comp hjQ)
  have huQ2 : ComputableInPolyTime encQ2 unaryUnit
      (fun p : (((PermConjAlignInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ p.1.2) := pfst.comp psnd
  have hvQ2 : ComputableInPolyTime encQ2 unaryUnit
      (fun p : (((PermConjAlignInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ p.2) := psnd
  have hmatchQ2 := ((pgetD hwQ2 (padd (pmul hiQ2 hnQ2) huQ2)).and
    (pgetD hwQ2 (padd (pmul hjQ2 hnQ2) hvQ2))).and
    (pgetD hbitsQ2 (padd (pmul hnQ2 hnQ2) (padd (pmul huQ2 hnQ2) hvQ2)))
  have hmatchQ := hnQ.exists_lt ((pfst.comp hnQ).exists_lt hmatchQ2)
  have hscore := (pmul hn hn).count_lt (hAentryQ.and hmatchQ)
  have hver := hpermOk.and (ple hk hscore)
  refine inNP_iff.mpr ⟨Polynomial.X, _, hver, fun I ↦ ?_⟩
  rw [mem_permConjAlignLanguage_iff_exists_perm_card]
  simp only [Polynomial.eval_X, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Function.comp_apply]
  let flatAB :=
    ((List.finRange I.size).flatMap fun i ↦ (List.finRange I.size).map fun j ↦ I.matA i j) ++
    ((List.finRange I.size).flatMap fun i ↦ (List.finRange I.size).map fun j ↦ I.matB i j)
  have hbitsA_getD : ∀ i j : Fin I.size,
      flatAB.getD (i.1 * I.size + j.1) false = I.matA i j := by
    intro i j
    have hlt : i.1 * I.size + j.1 < I.size * I.size :=
      calc i.1 * I.size + j.1 < i.1 * I.size + I.size := Nat.add_lt_add_left j.2 _
        _ = (i.1 + 1) * I.size := by rw [Nat.add_one_mul]
        _ ≤ I.size * I.size := Nat.mul_le_mul_right I.size i.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by
      simp [List.length_flatMap, List.map_const', List.sum_replicate, hlt]),
      getElem?_flatMap_const (m := I.size) (fun _ ↦ by simp) _ i.1 j.1 j.2]
    simp [i.2, j.2]
  have hbitsB_getD : ∀ u v : Fin I.size,
      flatAB.getD (I.size * I.size + (u.1 * I.size + v.1)) false = I.matB u v := by
    intro u v
    have hlenA : ((List.finRange I.size).flatMap fun i ↦
        (List.finRange I.size).map fun j ↦ I.matA i j).length = I.size * I.size := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenA,
      Nat.add_sub_cancel_left,
      getElem?_flatMap_const (m := I.size) (fun _ ↦ by simp) _ u.1 v.1 v.2]
    simp [u.2, v.2]
  have hlen_enc : I.size * I.size ≤ (encodePermConjAlign I).length := by
    rw [encodePermConjAlign_apply, List.length_append, List.length_map, List.length_map,
      List.length_append]
    simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
      List.sum_replicate, smul_eq_mul, length_unaryUnit]
    omega
  constructor
  · rintro ⟨σ, hσ⟩
    let w : List Bool := (List.finRange I.size).flatMap fun i ↦
      (List.finRange I.size).map fun u ↦ decide (σ i = u)
    have hw_len : w.length ≤ (encodePermConjAlign I).length := by
      have : w.length = I.size * I.size := by
        simp [w, List.length_flatMap, List.map_const', List.sum_replicate]
      omega
    have hw_getD : ∀ i u : Fin I.size,
        w.getD (i.1 * I.size + u.1) false = decide (σ i = u) := by
      intro i u
      rw [List.getD_eq_getElem?_getD,
        getElem?_flatMap_const (m := I.size) (fun _ ↦ by simp) _ i.1 u.1 u.2]
      simp [i.2, u.2]
    refine ⟨w, hw_len, ⟨?_, ?_⟩, ?_⟩
    · intro i hi
      have hnodup : ((List.range I.size).filter fun u ↦ w.getD (i * I.size + u) false).Nodup :=
        List.Nodup.filter _ List.nodup_range
      have hmem : ∀ u : ℕ,
          u ∈ (List.range I.size).filter (fun u ↦ w.getD (i * I.size + u) false) ↔
            u = (σ ⟨i, hi⟩).1 := by
        intro u
        simp only [List.mem_filter, List.mem_range]
        refine ⟨fun ⟨hu, hget⟩ ↦ ?_, fun h ↦ ?_⟩
        · have := hw_getD ⟨i, hi⟩ ⟨u, hu⟩
          rw [hget] at this
          exact (congrArg Fin.val (of_decide_eq_true this.symm)).symm
        · subst h
          exact ⟨(σ ⟨i, hi⟩).2, by simpa using hw_getD ⟨i, hi⟩ (σ ⟨i, hi⟩)⟩
      have hset : ((List.range I.size).filter fun u ↦ w.getD (i * I.size + u) false).toFinset =
          {(σ ⟨i, hi⟩).1} := by
        ext u; simp only [List.mem_toFinset, Finset.mem_singleton]; exact hmem u
      rw [← List.toFinset_card_of_nodup hnodup, hset, Finset.card_singleton]
    · intro u hu
      have hnodup : ((List.range I.size).filter fun i ↦ w.getD (i * I.size + u) false).Nodup :=
        List.Nodup.filter _ List.nodup_range
      have hmem : ∀ i : ℕ,
          i ∈ (List.range I.size).filter (fun i ↦ w.getD (i * I.size + u) false) ↔
            i = (σ⁻¹ ⟨u, hu⟩).1 := by
        intro i
        simp only [List.mem_filter, List.mem_range]
        refine ⟨fun ⟨hi, hget⟩ ↦ ?_, fun h ↦ ?_⟩
        · have := hw_getD ⟨i, hi⟩ ⟨u, hu⟩
          rw [hget] at this
          have heq : σ ⟨i, hi⟩ = ⟨u, hu⟩ := of_decide_eq_true this.symm
          exact congrArg Fin.val (by simpa using congrArg σ.symm heq)
        · subst h
          exact ⟨(σ⁻¹ ⟨u, hu⟩).2, by simpa using hw_getD (σ⁻¹ ⟨u, hu⟩) ⟨u, hu⟩⟩
      have hset : ((List.range I.size).filter fun i ↦ w.getD (i * I.size + u) false).toFinset =
          {(σ⁻¹ ⟨u, hu⟩).1} := by
        ext i; simp only [List.mem_toFinset, Finset.mem_singleton]; exact hmem i
      change ((List.range I.size).filter fun i ↦ w.getD (i * I.size + u) false).length = 1
      rw [← List.toFinset_card_of_nodup hnodup, hset, Finset.card_singleton]
    · have hscore_eq : ((List.range (I.size * I.size)).filter fun q ↦
          flatAB.getD q false &&
          (List.range I.size).any fun u ↦ (List.range I.size).any fun v ↦
            w.getD (q / I.size * I.size + u) false &&
            w.getD (q % I.size * I.size + v) false &&
            flatAB.getD (I.size * I.size + (u * I.size + v)) false).length =
          ((Finset.univ : Finset (Fin I.size × Fin I.size)).filter
            fun p ↦ I.matA p.1 p.2 = true ∧ I.matB (σ p.1) (σ p.2) = true).card := by
        rcases Nat.eq_zero_or_pos I.size with h0 | hn_pos
        · simp [h0]
        · have hnodup : ((List.range (I.size * I.size)).filter fun q ↦
              flatAB.getD q false &&
              (List.range I.size).any fun u ↦ (List.range I.size).any fun v ↦
                w.getD (q / I.size * I.size + u) false &&
                w.getD (q % I.size * I.size + v) false &&
                flatAB.getD (I.size * I.size + (u * I.size + v)) false).Nodup :=
            List.Nodup.filter _ List.nodup_range
          rw [← List.toFinset_card_of_nodup hnodup]
          refine Finset.card_bij
            (fun q _ ↦
              if hq : q < I.size * I.size then
                (⟨q / I.size, (Nat.div_lt_iff_lt_mul hn_pos).mpr hq⟩,
                 ⟨q % I.size, Nat.mod_lt q hn_pos⟩)
              else (⟨0, hn_pos⟩, ⟨0, hn_pos⟩)) ?_ ?_ ?_
          · intro q hq
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
              List.any_eq_true] at hq
            simp only [hq.1, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
            let i : Fin I.size := ⟨q / I.size, (Nat.div_lt_iff_lt_mul hn_pos).mpr hq.1⟩
            let j : Fin I.size := ⟨q % I.size, Nat.mod_lt q hn_pos⟩
            have hdivmod : i.1 * I.size + j.1 = q := by
              have := Nat.div_add_mod' q I.size; exact this
            have hA : I.matA i j = true := by
              rw [← hbitsA_getD i j, hdivmod]; exact hq.2.1
            rcases hq.2.2 with ⟨u, hu, v, hv, ⟨hwi, hwj⟩, hB⟩
            have hwi' : w.getD (i.1 * I.size + u) false = true := hwi
            have hwj' : w.getD (j.1 * I.size + v) false = true := hwj
            have hu_eq : σ i = ⟨u, hu⟩ :=
              of_decide_eq_true ((hw_getD i ⟨u, hu⟩).symm.trans hwi')
            have hv_eq : σ j = ⟨v, hv⟩ :=
              of_decide_eq_true ((hw_getD j ⟨v, hv⟩).symm.trans hwj')
            have hB' : I.matB (σ i) (σ j) = true := by
              rw [hu_eq, hv_eq, ← hbitsB_getD ⟨u, hu⟩ ⟨v, hv⟩]; exact hB
            exact ⟨hA, hB'⟩
          · intro q₁ hq₁ q₂ hq₂ heq
            have h1 : q₁ < I.size * I.size :=
              List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hq₁)).1
            have h2 : q₂ < I.size * I.size :=
              List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hq₂)).1
            simp only [h1, h2, ↓reduceDIte] at heq
            have hd1 : q₁ / I.size = q₂ / I.size :=
              congrArg (fun p : Fin I.size × Fin I.size ↦ p.1.1) heq
            have hd2 : q₁ % I.size = q₂ % I.size :=
              congrArg (fun p : Fin I.size × Fin I.size ↦ p.2.1) heq
            rw [← Nat.div_add_mod' q₁ I.size, ← Nat.div_add_mod' q₂ I.size, hd1, hd2]
          · rintro ⟨i, j⟩ hij
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
            have hlt : i.1 * I.size + j.1 < I.size * I.size :=
              calc i.1 * I.size + j.1 < i.1 * I.size + I.size := Nat.add_lt_add_left j.2 _
                _ = (i.1 + 1) * I.size := by rw [Nat.add_one_mul]
                _ ≤ I.size * I.size := Nat.mul_le_mul_right I.size i.2
            have hdiv : (i.1 * I.size + j.1) / I.size = i.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt j.2, zero_add]
            have hmod : (i.1 * I.size + j.1) % I.size = j.1 := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
            refine ⟨i.1 * I.size + j.1, ?_, by simp [hlt, hdiv, hmod]⟩
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
              List.any_eq_true]
            refine ⟨hlt, by rw [hbitsA_getD i j]; exact hij.1,
              (σ i).1, (σ i).2, (σ j).1, (σ j).2, ?_, ?_⟩
            · rw [hdiv, hmod]
              exact ⟨by simpa using hw_getD i (σ i), by simpa using hw_getD j (σ j)⟩
            · rw [hbitsB_getD (σ i) (σ j)]; exact hij.2
      change I.target ≤ ((List.range (I.size * I.size)).filter fun q ↦
        flatAB.getD q false &&
        (List.range I.size).any fun u ↦ (List.range I.size).any fun v ↦
          w.getD (q / I.size * I.size + u) false &&
          w.getD (q % I.size * I.size + v) false &&
          flatAB.getD (I.size * I.size + (u * I.size + v)) false).length
      rw [hscore_eq]
      exact hσ
  · rintro ⟨w, _, ⟨hrow, hcol⟩, hscore⟩
    have hex_unique : ∀ i : Fin I.size,
        ∃! u : Fin I.size, w.getD (i.1 * I.size + u.1) false = true := by
      intro i
      rcases List.length_eq_one_iff.mp (hrow i.1 i.2) with ⟨a, ha⟩
      have ha_mem : a ∈ (List.range I.size).filter (fun u ↦ w.getD (i.1 * I.size + u) false) := by
        rw [ha]; exact List.mem_singleton.mpr rfl
      obtain ⟨ha_lt, ha_true⟩ := List.mem_filter.mp ha_mem
      refine ⟨⟨a, List.mem_range.mp ha_lt⟩, ha_true, fun u hu ↦ ?_⟩
      have hu_mem : u.1 ∈ (List.range I.size).filter (fun u ↦ w.getD (i.1 * I.size + u) false) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr u.2, hu⟩
      rw [ha, List.mem_singleton] at hu_mem
      exact Fin.ext hu_mem
    choose f hf_true hf_uniq using hex_unique
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      rcases List.length_eq_one_iff.mp (hcol (f i₁).1 (f i₁).2) with ⟨a, ha⟩
      have h1 : i₁.1 ∈
          (List.range I.size).filter (fun i ↦ w.getD (i * I.size + (f i₁).1) false) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr i₁.2, hf_true i₁⟩
      have h2 : i₂.1 ∈
          (List.range I.size).filter (fun i ↦ w.getD (i * I.size + (f i₁).1) false) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr i₂.2, heq ▸ hf_true i₂⟩
      rw [ha, List.mem_singleton] at h1 h2
      exact Fin.ext (h1.trans h2.symm)
    let σ : Equiv.Perm (Fin I.size) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, hscore.trans ?_⟩
    rcases Nat.eq_zero_or_pos I.size with h0 | hn_pos
    · simp [h0]
    · have hnodup : ((List.range (I.size * I.size)).filter fun q ↦
          flatAB.getD q false &&
          (List.range I.size).any fun u ↦ (List.range I.size).any fun v ↦
            w.getD (q / I.size * I.size + u) false &&
            w.getD (q % I.size * I.size + v) false &&
            flatAB.getD (I.size * I.size + (u * I.size + v)) false).Nodup :=
        List.Nodup.filter _ List.nodup_range
      rw [← List.toFinset_card_of_nodup hnodup]
      refine Finset.card_le_card_of_injOn
        (fun q ↦
          if hq : q < I.size * I.size then
            (⟨q / I.size, (Nat.div_lt_iff_lt_mul hn_pos).mpr hq⟩,
             ⟨q % I.size, Nat.mod_lt q hn_pos⟩)
          else (⟨0, hn_pos⟩, ⟨0, hn_pos⟩)) ?_ ?_
      · intro q hq
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range,
          Bool.and_eq_true, List.any_eq_true] at hq
        simp only [hq.1, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        let i : Fin I.size := ⟨q / I.size, (Nat.div_lt_iff_lt_mul hn_pos).mpr hq.1⟩
        let j : Fin I.size := ⟨q % I.size, Nat.mod_lt q hn_pos⟩
        have hdivmod : i.1 * I.size + j.1 = q := Nat.div_add_mod' q I.size
        have hA : I.matA i j = true := by
          rw [← hbitsA_getD i j, hdivmod]; exact hq.2.1
        rcases hq.2.2 with ⟨u, hu, v, hv, ⟨hwi, hwj⟩, hB⟩
        have hu_eq : ⟨u, hu⟩ = σ i := hf_uniq i ⟨u, hu⟩ hwi
        have hv_eq : ⟨v, hv⟩ = σ j := hf_uniq j ⟨v, hv⟩ hwj
        have hB' : I.matB (σ i) (σ j) = true := by
          rw [← hu_eq, ← hv_eq, ← hbitsB_getD ⟨u, hu⟩ ⟨v, hv⟩]; exact hB
        exact ⟨hA, hB'⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        have h1 : q₁ < I.size * I.size :=
          List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hq₁)).1
        have h2 : q₂ < I.size * I.size :=
          List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hq₂)).1
        simp only [h1, h2, ↓reduceDIte] at heq
        have hd1 : q₁ / I.size = q₂ / I.size :=
          congrArg (fun p : Fin I.size × Fin I.size ↦ p.1.1) heq
        have hd2 : q₁ % I.size = q₂ % I.size :=
          congrArg (fun p : Fin I.size × Fin I.size ↦ p.2.1) heq
        rw [← Nat.div_add_mod' q₁ I.size, ← Nat.div_add_mod' q₂ I.size, hd1, hd2]

/-- Unconditional $\mathsf{NP}$-completeness of pairwise alignment under $S_n$ matrix conjugation
(`permConjAlignLanguage`) under `encodePermConjAlign`. -/
theorem permConjAlignLanguage_isNPComplete :
    IsNPComplete encodePermConjAlign permConjAlignLanguage :=
  isNPComplete_iff.mpr ⟨permConjAlignLanguage_inNP, permConjAlignLanguage_isNPHard⟩

end PermConjComplexity

end Papers.arxiv_2610_24191

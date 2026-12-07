module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Ranjan Pathy and Hamed Rahimian,
   "An Intersection Cutting Plane Algorithm for Chance-Constrained Programs with Finite Support",
   arXiv:2609.33946 (v1), https://arxiv.org/abs/2609.33946. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33946.SubmodularEnvelope

/-!
# Submodular Intersection Cut Derivation and Boxed Half-Space Counterexamples

Formalizes Section 4.2.3 of Soumya Ranjan Pathy and Hamed Rahimian, *An Intersection Cutting
Plane Algorithm for Chance-Constrained Programs with Finite Support* (`arXiv:2609.33946v1`),
covering:

- **Unboxed $S$-free half-space (repaired Lemma 4.1)**: `submodularHalfspace`,
  `isClosed_submodularHalfspace`, `convex_submodularHalfspace`,
  `mem_interior_submodularHalfspace_iff`, and `isClosedConvexSFree_submodularHalfspace`.
- **Boxed half-space (literal Lemma 4.1) and discrepancy counterexamples**:
  `submodularBoxedHalfspace`, `isClosedConvexSFree_submodularBoxedHalfspace`,
  `exists_notMem_interior_submodularBoxedHalfspace`, and
  `exists_stepLength_ne_formula_submodularBoxedHalfspace`.
- **Closed-form exit distances and Submodular Intersection Cut (Lemma 4.2, Eq. (12),
  Theorem 4.1, Eq. (13))**:
  `stepLength_submodularHalfspace_of_nonpos`, `stepLength_submodularHalfspace_of_pos`,
  `invStepLength_submodularHalfspace`,
  `submodularIntersectionCut_mixingKnapsack_valid_and_violated`,
  `submodularIntersectionCut_valid_and_violated`, and
  `submodularIntersectionCut_of_lt_extendedEnvFn`.

## Main declarations (in `namespace Papers.arxiv_2609_33946`)

- `submodularHalfspace`, `isClosedConvexSFree_submodularHalfspace`, `submodularBoxedHalfspace`,
  `isClosedConvexSFree_submodularBoxedHalfspace`,
  `exists_notMem_interior_submodularBoxedHalfspace`,
  `exists_stepLength_ne_formula_submodularBoxedHalfspace`.
- `stepLength_submodularHalfspace_of_nonpos`, `stepLength_submodularHalfspace_of_pos`,
  `invStepLength_submodularHalfspace`,
  `submodularIntersectionCut_mixingKnapsack_valid_and_violated`,
  `submodularIntersectionCut_valid_and_violated`,
  `submodularIntersectionCut_of_lt_extendedEnvFn`.

## Formalization Notes

Documents and resolves Discrepancy 2 in `main_R0.tex` (`arXiv:2609.33946v1`): while
`submodularBoxedHalfspace π` is closed, convex, and $S$-free
(`isClosedConvexSFree_submodularBoxedHalfspace`), dropping the redundant $[0, 1]^N$ box
constraint in $\mathcal{H}_\pi$ repairs the interiority claim (`main_R0.tex:471`) and
Lemma 4.2 (`main_R0.tex:476-486`), substantiated by
`exists_notMem_interior_submodularBoxedHalfspace` and
`exists_stepLength_ne_formula_submodularBoxedHalfspace`.
-/

public section

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2609_33946

open Optimization.Combinatorial

/-! ### Section 4.2.3: Submodular Intersection Cut Derivation -/

section SubmodularHalfspace

variable {Ω : Type*} [Fintype Ω]

private def dotCLM (π : Ω → ℝ) : (Ω → ℝ) →L[ℝ] ℝ :=
  ∑ ω : Ω, π ω • ContinuousLinearMap.proj ω

private lemma dotCLM_apply (π z : Ω → ℝ) : dotCLM π z = π ⬝ᵥ z := by
  simp [dotCLM, dotProduct]

private def submodularHalfspaceCLM (π : Ω → ℝ) : (ℝ × (Ω → ℝ)) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (Ω → ℝ) - (dotCLM π).comp (ContinuousLinearMap.snd ℝ ℝ (Ω → ℝ))

private lemma submodularHalfspaceCLM_apply (π : Ω → ℝ) (q : ℝ × (Ω → ℝ)) :
    submodularHalfspaceCLM π q = q.1 - π ⬝ᵥ q.2 := by
  simp [submodularHalfspaceCLM, dotCLM_apply]

/-- Unboxed closed half-space `{(y, z) ∈ ℝ × ℝ^Ω | y ≤ π ⬝ᵥ z}` repairing Lemma 4.1
(`main_R0.tex:466`). -/
def submodularHalfspace (π : Ω → ℝ) : Set (ℝ × (Ω → ℝ)) :=
  {q | q.1 ≤ π ⬝ᵥ q.2}

lemma submodularHalfspace_def (π : Ω → ℝ) :
    submodularHalfspace π = {q | q.1 ≤ π ⬝ᵥ q.2} := by
  rw [submodularHalfspace]

@[simp, grind =]
lemma mem_submodularHalfspace_iff {π : Ω → ℝ} {q : ℝ × (Ω → ℝ)} :
    q ∈ submodularHalfspace π ↔ q.1 ≤ π ⬝ᵥ q.2 := by
  rw [submodularHalfspace_def]; rfl

private lemma submodularHalfspace_eq_clm (π : Ω → ℝ) :
    submodularHalfspace π = {q | submodularHalfspaceCLM π q ≤ 0} := by
  ext q
  simp [submodularHalfspaceCLM_apply]

/-- `submodularHalfspace π` is closed. -/
theorem isClosed_submodularHalfspace (π : Ω → ℝ) : IsClosed (submodularHalfspace π) := by
  rw [submodularHalfspace_eq_clm]
  exact isClosed_le (submodularHalfspaceCLM π).continuous continuous_const

/-- `submodularHalfspace π` is convex. -/
theorem convex_submodularHalfspace (π : Ω → ℝ) : Convex ℝ (submodularHalfspace π) := by
  rw [submodularHalfspace_eq_clm]
  exact (convex_Iic 0).linear_preimage (submodularHalfspaceCLM π).toLinearMap

/-- Interior characterization of `submodularHalfspace π`: `q ∈ interior (submodularHalfspace π)` if
and only if `q.1 < π ⬝ᵥ q.2`. -/
@[simp]
theorem mem_interior_submodularHalfspace_iff {π : Ω → ℝ} {q : ℝ × (Ω → ℝ)} :
    q ∈ interior (submodularHalfspace π) ↔ q.1 < π ⬝ᵥ q.2 := by
  rw [submodularHalfspace_eq_clm]
  constructor
  · intro hq
    have hq_le : q.1 ≤ π ⬝ᵥ q.2 :=
      sub_nonpos.mp (by simpa [submodularHalfspaceCLM_apply] using interior_subset hq)
    refine lt_of_le_of_ne hq_le fun heq ↦ ?_
    have hcont : Continuous fun t : ℝ ↦ q + t • (1, (0 : Ω → ℝ)) := by fun_prop
    have htend : Filter.Tendsto (fun t : ℝ ↦ q + t • (1, (0 : Ω → ℝ)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds q) := by
      simpa [zero_smul, add_zero] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    obtain ⟨t, ht_pos, ht_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Set.Ioi 0))
      (htend.eventually (mem_interior_iff_mem_nhds.mp hq))).exists
    have ht0 : 0 < t := Set.mem_Ioi.mp ht_pos
    have hle : submodularHalfspaceCLM π (q + t • (1, (0 : Ω → ℝ))) ≤ 0 := ht_mem
    simp [submodularHalfspaceCLM_apply, heq] at hle
    linarith
  · intro hlt
    have hlt0 : submodularHalfspaceCLM π q < 0 := by
      rw [submodularHalfspaceCLM_apply, sub_lt_zero]
      exact hlt
    exact interior_maximal (fun _ hx ↦ le_of_lt hx)
      (isOpen_lt (submodularHalfspaceCLM π).continuous continuous_const) hlt0

/-- **Repaired S-freeness**: for every `π ∈ epmSet h`, the unboxed closed half-space
`submodularHalfspace π` is closed, convex, and S-free with respect to `submodularHypercubeEpi h`. -/
theorem isClosedConvexSFree_submodularHalfspace {h π : Ω → ℝ} (hπ : π ∈ epmSet h) :
    IsClosedConvexSFree (submodularHypercubeEpi h) (submodularHalfspace π) := by
  rw [isClosedConvexSFree_iff]
  refine ⟨isClosed_submodularHalfspace π, convex_submodularHalfspace π, ?_⟩
  rw [Optimization.LatticeFree.isLatticeFreeOn_iff, Set.disjoint_left]
  rintro ⟨y, z⟩ hy_int hy_epi
  rw [mem_interior_submodularHalfspace_iff] at hy_int
  rw [mem_submodularHypercubeEpi_iff] at hy_epi
  have hdot := (mem_epmSet_iff_hypercube.mp hπ) z hy_epi.1
  linarith [hy_epi.2]

/-- The original boxed half-space `{(y, z) ∈ ℝ × [0, 1]^Ω | y ≤ π ⬝ᵥ z}` from the source text,
retained explicitly to exhibit the two Discrepancy 2 counterexamples. -/
def submodularBoxedHalfspace (π : Ω → ℝ) : Set (ℝ × (Ω → ℝ)) :=
  {q | (∀ ω, 0 ≤ q.2 ω ∧ q.2 ω ≤ 1) ∧ q.1 ≤ π ⬝ᵥ q.2}

lemma submodularBoxedHalfspace_def (π : Ω → ℝ) :
    submodularBoxedHalfspace π = {q | (∀ ω, 0 ≤ q.2 ω ∧ q.2 ω ≤ 1) ∧ q.1 ≤ π ⬝ᵥ q.2} := by
  rw [submodularBoxedHalfspace]

@[simp, grind =]
lemma mem_submodularBoxedHalfspace_iff {π : Ω → ℝ} {q : ℝ × (Ω → ℝ)} :
    q ∈ submodularBoxedHalfspace π ↔ (∀ ω, 0 ≤ q.2 ω ∧ q.2 ω ≤ 1) ∧ q.1 ≤ π ⬝ᵥ q.2 := by
  rw [submodularBoxedHalfspace_def]; rfl

/-- **Boxed half-space $S$-freeness (literal Lemma 4.1)**: for every `π ∈ epmSet h`,
`submodularBoxedHalfspace π` is closed, convex, and $S$-free with respect to
`submodularHypercubeEpi h`, though its interiority and ray-exit claims fail as shown below. -/
theorem isClosedConvexSFree_submodularBoxedHalfspace {h π : Ω → ℝ} (hπ : π ∈ epmSet h) :
    IsClosedConvexSFree (submodularHypercubeEpi h) (submodularBoxedHalfspace π) := by
  have hbox_eq : submodularBoxedHalfspace π =
      submodularHalfspace π ∩ ⋂ ω : Ω, (fun q : ℝ × (Ω → ℝ) ↦ q.2 ω) ⁻¹' Set.Icc 0 1 := by
    ext q
    simp [submodularBoxedHalfspace, submodularHalfspace, and_comm]
  rw [isClosedConvexSFree_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [hbox_eq]
    exact (isClosed_submodularHalfspace π).inter
      (isClosed_iInter fun ω ↦ isClosed_Icc.preimage (by fun_prop))
  · rw [hbox_eq]
    exact (convex_submodularHalfspace π).inter
      (convex_iInter fun ω ↦ (convex_Icc (0 : ℝ) 1).linear_preimage
        ((LinearMap.proj ω).comp (LinearMap.snd ℝ ℝ (Ω → ℝ))))
  · rw [Optimization.LatticeFree.isLatticeFreeOn_iff, Set.disjoint_left]
    rintro ⟨y, z⟩ hy_int hy_epi
    have hy_int' : (y, z) ∈ interior (submodularHalfspace π) :=
      interior_mono (fun _ hq ↦ (mem_submodularBoxedHalfspace_iff.mp hq).2) hy_int
    rw [mem_interior_submodularHalfspace_iff] at hy_int'
    rw [mem_submodularHypercubeEpi_iff] at hy_epi
    have hdot := (mem_epmSet_iff_hypercube.mp hπ) z hy_epi.1
    linarith [hy_epi.2]

/-- **Discrepancy 2 (interiority failure for the boxed half-space)**: at a fractional LP point
`q = (0, ![1, 1/2])` with `h = ![1, 1]` and `π = greedyVec ...`, we have `q.1 < extendedEnvFn h q.2`
and `extendedEnvFn h q.2 = π ⬝ᵥ q.2`, yet `q ∉ interior (submodularBoxedHalfspace π)` since
`q.2 0 = 1` lies on the unit-cube boundary. -/
theorem exists_notMem_interior_submodularBoxedHalfspace :
    ∃ (h π : Fin 2 → ℝ) (q : ℝ × (Fin 2 → ℝ)),
      (∀ ω, 0 ≤ h ω) ∧ π ∈ epmSet h ∧ (∀ ω, 0 ≤ q.2 ω ∧ q.2 ω ≤ 1) ∧
      extendedEnvFn h q.2 = π ⬝ᵥ q.2 ∧ q.1 < extendedEnvFn h q.2 ∧
      q ∉ interior (submodularBoxedHalfspace π) := by
  let h : Fin 2 → ℝ := ![(1 : ℝ), 1]
  let π : Fin 2 → ℝ := ![(1 : ℝ), 0]
  let q : ℝ × (Fin 2 → ℝ) := (0, ![(1 : ℝ), 1 / 2])
  have hh : ∀ ω, 0 ≤ h ω := fun ω ↦ by fin_cases ω <;> norm_num [h]
  have hπ : π ∈ epmSet h := by
    rw [mem_epmSet_iff_hypercube]
    intro z hz
    rcases hz 0 with h0 | h1
    · have hdot : π ⬝ᵥ z = 0 := by simp [π, dotProduct, Fin.sum_univ_two, h0]
      rw [hdot, submodularReqHyperFn_def]
      exact submodularReqFn_nonneg hh _
    · have hmem : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)).filter fun ω ↦ z ω = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h1⟩
      have hle : h 0 ≤ submodularReqHyperFn h z := by
        rw [submodularReqHyperFn_def]
        exact le_submodularReqFn_of_mem h hmem
      simpa [π, dotProduct, Fin.sum_univ_two, h1, h] using hle
  have hbox : ∀ ω, 0 ≤ q.2 ω ∧ q.2 ω ≤ 1 := fun ω ↦ by fin_cases ω <;> norm_num [q]
  have henv : extendedEnvFn h q.2 = π ⬝ᵥ q.2 := by
    rw [extendedEnvFn_eq_lovaszExtension hh]
    have hanti : Antitone (q.2 ∘ Equiv.refl (Fin 2)) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [q]
    rw [lovaszExtension_eq_sum_greedyVec _ hanti, Fin.sum_univ_two]
    have hg0 : greedyVec (submodularReqFn h) (Equiv.refl (Fin 2)) 0 = 1 := by
      have hp1 : chainPrefix (Equiv.refl (Fin 2)) (0 : Fin 2).succ = {0} := by decide
      have hp0 : chainPrefix (Equiv.refl (Fin 2)) (0 : Fin 2).castSucc = ∅ := by decide
      have hg := greedyVec_sigma (submodularReqFn h) (Equiv.refl (Fin 2)) 0
      rw [Equiv.refl_apply, hp1, hp0, submodularReqFn_singleton, submodularReqFn_empty,
        sub_zero] at hg
      simpa [h] using hg
    have hg1 : greedyVec (submodularReqFn h) (Equiv.refl (Fin 2)) 1 = 0 := by
      have hp2 : chainPrefix (Equiv.refl (Fin 2)) (1 : Fin 2).succ = {0, 1} := by decide
      have hp1 : chainPrefix (Equiv.refl (Fin 2)) (1 : Fin 2).castSucc = {0} := by decide
      have hg := greedyVec_sigma (submodularReqFn h) (Equiv.refl (Fin 2)) 1
      rw [Equiv.refl_apply, hp2, hp1] at hg
      have h01 : submodularReqFn h {0, 1} = 1 := by
        rw [submodularReqFn_of_nonempty h (by decide),
          Finset.sup'_insert (H := Finset.singleton_nonempty 1)]
        simp [h]
      rw [h01, submodularReqFn_singleton] at hg
      norm_num [h] at hg
      exact hg
    rw [hg0, hg1]
    norm_num [π, q, dotProduct, Fin.sum_univ_two]
  have hlt : q.1 < extendedEnvFn h q.2 := by
    rw [henv]
    norm_num [π, q, dotProduct, Fin.sum_univ_two]
  have hnot_int : q ∉ interior (submodularBoxedHalfspace π) := by
    intro hint
    have hcont : Continuous fun t : ℝ ↦ q + t • (0, Pi.single (0 : Fin 2) (1 : ℝ)) := by fun_prop
    have htend : Filter.Tendsto (fun t : ℝ ↦ q + t • (0, Pi.single (0 : Fin 2) (1 : ℝ)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds q) := by
      simpa [zero_smul, add_zero] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    obtain ⟨t, ht_pos, ht_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Set.Ioi 0))
      (htend.eventually (mem_interior_iff_mem_nhds.mp hint))).exists
    have hle : (q + t • (0, Pi.single (0 : Fin 2) (1 : ℝ))).2 0 ≤ 1 :=
      (mem_submodularBoxedHalfspace_iff.mp ht_mem).1 (0 : Fin 2) |>.2
    have hq_val : (q + t • (0, Pi.single (0 : Fin 2) (1 : ℝ))).2 0 = 1 + t := by
      have hp : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 1 := by simp
      calc (q + t • (0, Pi.single (0 : Fin 2) (1 : ℝ))).2 0
          = q.2 0 + t * (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 := rfl
        _ = 1 + t := by rw [hp, mul_one]; rfl
    have ht0 : 0 < t := Set.mem_Ioi.mp ht_pos
    rw [hq_val] at hle
    linarith
  exact ⟨h, π, q, hh, hπ, hbox, henv, hlt, hnot_int⟩

/-- **Discrepancy 2 (step-length failure for the boxed half-space)**: even at the strict interior
point `qbar = (0, ![1/2, 1/2])` with `h = ![1, 1]` and `π = ![0, 1]`, the boxed half-space
`submodularBoxedHalfspace π` violates the ray-exit distance formula along both `r₁ = (1, ![10, 0])`
(giving `1/20 ≠ 1/2`) and `r₂ = (0, ![1, 0])` (giving `1/2 ≠ ⊤`). -/
theorem exists_stepLength_ne_formula_submodularBoxedHalfspace :
    ∃ (h π : Fin 2 → ℝ) (qbar r₁ r₂ : ℝ × (Fin 2 → ℝ)),
      (∀ ω, 0 ≤ h ω) ∧ π ∈ epmSet h ∧ qbar ∈ interior (submodularBoxedHalfspace π) ∧
      extendedEnvFn h qbar.2 = π ⬝ᵥ qbar.2 ∧
      0 < r₁.1 - π ⬝ᵥ r₁.2 ∧
      Optimization.LatticeFree.stepLength (submodularBoxedHalfspace π) qbar r₁ ≠
        ENNReal.ofReal ((π ⬝ᵥ qbar.2 - qbar.1) / (r₁.1 - π ⬝ᵥ r₁.2)) ∧
      r₂.1 - π ⬝ᵥ r₂.2 ≤ 0 ∧
      Optimization.LatticeFree.stepLength (submodularBoxedHalfspace π) qbar r₂ ≠ ⊤ := by
  let h : Fin 2 → ℝ := ![(1 : ℝ), 1]
  let π : Fin 2 → ℝ := ![(0 : ℝ), 1]
  let qbar : ℝ × (Fin 2 → ℝ) := (0, ![(1 / 2 : ℝ), 1 / 2])
  let r₁ : ℝ × (Fin 2 → ℝ) := (1, ![(10 : ℝ), 0])
  let r₂ : ℝ × (Fin 2 → ℝ) := (0, ![(1 : ℝ), 0])
  have hh : ∀ ω, 0 ≤ h ω := fun ω ↦ by fin_cases ω <;> norm_num [h]
  have hπ : π ∈ epmSet h := by
    rw [mem_epmSet_iff_hypercube]
    intro z hz
    rcases hz 1 with h0 | h1
    · have hdot : π ⬝ᵥ z = 0 := by simp [π, dotProduct, Fin.sum_univ_two, h0]
      rw [hdot, submodularReqHyperFn_def]
      exact submodularReqFn_nonneg hh _
    · have hmem : (1 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)).filter fun ω ↦ z ω = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 1, h1⟩
      have hle : h 1 ≤ submodularReqHyperFn h z := by
        rw [submodularReqHyperFn_def]
        exact le_submodularReqFn_of_mem h hmem
      simpa [π, dotProduct, Fin.sum_univ_two, h1, h] using hle
  have hqbar_int : qbar ∈ interior (submodularBoxedHalfspace π) := by
    let U : Set (ℝ × (Fin 2 → ℝ)) :=
      {q | (∀ ω, 0 < q.2 ω ∧ q.2 ω < 1) ∧ q.1 < π ⬝ᵥ q.2}
    have hU_open : IsOpen U := by
      have h0 : IsOpen {q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0 ∧ q.2 0 < 1} :=
        (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_snd)).inter
          (isOpen_lt ((continuous_apply 0).comp continuous_snd) continuous_const)
      have h1 : IsOpen {q : ℝ × (Fin 2 → ℝ) | 0 < q.2 1 ∧ q.2 1 < 1} :=
        (isOpen_lt continuous_const ((continuous_apply 1).comp continuous_snd)).inter
          (isOpen_lt ((continuous_apply 1).comp continuous_snd) continuous_const)
      have h2 : IsOpen {q : ℝ × (Fin 2 → ℝ) | submodularHalfspaceCLM π q < 0} :=
        isOpen_lt (submodularHalfspaceCLM π).continuous continuous_const
      have hU_eq : U = ({q | 0 < q.2 0 ∧ q.2 0 < 1} ∩ {q | 0 < q.2 1 ∧ q.2 1 < 1}) ∩
          {q | submodularHalfspaceCLM π q < 0} := by
        ext q
        simp [U, Fin.forall_fin_two, submodularHalfspaceCLM_apply, and_assoc]
      rw [hU_eq]
      exact (h0.inter h1).inter h2
    refine interior_maximal (fun q hq ↦ ?_) hU_open
      ⟨fun ω ↦ by fin_cases ω <;> norm_num [qbar], ?_⟩
    · dsimp only [U] at hq
      exact mem_submodularBoxedHalfspace_iff.mpr
        ⟨fun ω ↦ ⟨(hq.1 ω).1.le, (hq.1 ω).2.le⟩, hq.2.le⟩
    · norm_num [qbar, π, dotProduct, Fin.sum_univ_two]
  have henv : extendedEnvFn h qbar.2 = π ⬝ᵥ qbar.2 := by
    rw [extendedEnvFn_eq_lovaszExtension hh]
    have hanti : Antitone (qbar.2 ∘ Equiv.swap 0 1) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [qbar]
    rw [lovaszExtension_eq_sum_greedyVec _ hanti, Fin.sum_univ_two]
    have hg1 : greedyVec (submodularReqFn h) (Equiv.swap 0 1) 1 = 1 := by
      have hp1 : chainPrefix (Equiv.swap 0 1) (0 : Fin 2).succ = {1} := by decide
      have hp0 : chainPrefix (Equiv.swap 0 1) (0 : Fin 2).castSucc = ∅ := by decide
      have hg := greedyVec_sigma (submodularReqFn h) (Equiv.swap 0 1) 0
      have hsw0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
      rw [hsw0, hp1, hp0, submodularReqFn_singleton, submodularReqFn_empty, sub_zero] at hg
      simpa [h] using hg
    have hg0 : greedyVec (submodularReqFn h) (Equiv.swap 0 1) 0 = 0 := by
      have hp2 : chainPrefix (Equiv.swap 0 1) (1 : Fin 2).succ = {0, 1} := by decide
      have hp1 : chainPrefix (Equiv.swap 0 1) (1 : Fin 2).castSucc = {1} := by decide
      have hg := greedyVec_sigma (submodularReqFn h) (Equiv.swap 0 1) 1
      have hsw1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
      rw [hsw1, hp2, hp1] at hg
      have h01 : submodularReqFn h {0, 1} = 1 := by
        rw [submodularReqFn_of_nonempty h (by decide),
          Finset.sup'_insert (H := Finset.singleton_nonempty 1)]
        simp [h]
      have hs1 : submodularReqFn h {1} = 1 := submodularReqFn_singleton h 1
      rw [h01, hs1] at hg
      norm_num [h] at hg
      exact hg
    rw [hg0, hg1]
    norm_num [π, qbar, dotProduct, Fin.sum_univ_two]
  have hr1_pos : 0 < r₁.1 - π ⬝ᵥ r₁.2 := by
    norm_num [r₁, π, dotProduct, Fin.sum_univ_two]
  have hr1_ne : Optimization.LatticeFree.stepLength (submodularBoxedHalfspace π) qbar r₁ ≠
      ENNReal.ofReal ((π ⬝ᵥ qbar.2 - qbar.1) / (r₁.1 - π ⬝ᵥ r₁.2)) := by
    have hstep_le : Optimization.LatticeFree.stepLength (submodularBoxedHalfspace π) qbar r₁ ≤
        ENNReal.ofReal (1 / 20 : ℝ) := by
      refine Optimization.LatticeFree.stepLength_le_of_forall_mem fun η hmem ↦ ?_
      have hle := ((mem_submodularBoxedHalfspace_iff.mp hmem).1 (0 : Fin 2)).2
      simp only [qbar, r₁, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero] at hle
      exact ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top (by norm_num) |>.mpr (by
        simpa using (show (η : ℝ) ≤ 1 / 20 by linarith))
    have hval : (π ⬝ᵥ qbar.2 - qbar.1) / (r₁.1 - π ⬝ᵥ r₁.2) = 1 / 2 := by
      norm_num [π, qbar, r₁, dotProduct, Fin.sum_univ_two]
    rw [hval]
    intro heq
    rw [heq] at hstep_le
    have h12 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hstep_le
    norm_num at h12
  have hr2_nonpos : r₂.1 - π ⬝ᵥ r₂.2 ≤ 0 := by
    norm_num [r₂, π, dotProduct, Fin.sum_univ_two]
  have hr2_ne : Optimization.LatticeFree.stepLength (submodularBoxedHalfspace π) qbar r₂ ≠ ⊤ := by
    have hstep_le : Optimization.LatticeFree.stepLength (submodularBoxedHalfspace π) qbar r₂ ≤
        ENNReal.ofReal (1 / 2 : ℝ) := by
      refine Optimization.LatticeFree.stepLength_le_of_forall_mem fun η hmem ↦ ?_
      have hle := ((mem_submodularBoxedHalfspace_iff.mp hmem).1 (0 : Fin 2)).2
      simp only [qbar, r₂, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero] at hle
      exact ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top (by norm_num) |>.mpr (by
        simpa using (show (η : ℝ) ≤ 1 / 2 by linarith))
    intro heq
    rw [heq] at hstep_le
    exact not_le_of_gt ENNReal.ofReal_lt_top hstep_le
  exact ⟨h, π, qbar, r₁, r₂, hh, hπ, hqbar_int, henv, hr1_pos, hr1_ne, hr2_nonpos, hr2_ne⟩

/-- Infinite step length `⊤` for `submodularHalfspace π` when `ry - π ⬝ᵥ rz ≤ 0`. -/
theorem stepLength_submodularHalfspace_of_nonpos {π : Ω → ℝ} {ybar : ℝ} {zbar : Ω → ℝ}
    (hy : ybar ≤ π ⬝ᵥ zbar) {ry : ℝ} {rz : Ω → ℝ} (hr : ry - π ⬝ᵥ rz ≤ 0) :
    Optimization.LatticeFree.stepLength (submodularHalfspace π) (ybar, zbar) (ry, rz) = ⊤ := by
  rw [submodularHalfspace_eq_clm]
  exact Optimization.LatticeFree.stepLength_halfspace_le_of_nonpos (submodularHalfspaceCLM π)
    (by rw [submodularHalfspaceCLM_apply]; exact sub_nonpos.mpr hy)
    (by rw [submodularHalfspaceCLM_apply]; exact hr)

/-- Finite step length formula (Eq. (12)) for `submodularHalfspace π` when
`0 < ry - π ⬝ᵥ rz`. -/
theorem stepLength_submodularHalfspace_of_pos {π : Ω → ℝ} {ybar : ℝ} {zbar : Ω → ℝ}
    (hy : ybar ≤ π ⬝ᵥ zbar) {ry : ℝ} {rz : Ω → ℝ} (hr : 0 < ry - π ⬝ᵥ rz) :
    Optimization.LatticeFree.stepLength (submodularHalfspace π) (ybar, zbar) (ry, rz) =
      ENNReal.ofReal ((π ⬝ᵥ zbar - ybar) / (ry - π ⬝ᵥ rz)) := by
  rw [submodularHalfspace_eq_clm]
  have h := Optimization.LatticeFree.stepLength_halfspace_le_of_pos (submodularHalfspaceCLM π)
    (b := 0) (xbar := (ybar, zbar)) (r := (ry, rz))
    (by rw [submodularHalfspaceCLM_apply]; exact sub_nonpos.mpr hy)
    (by rw [submodularHalfspaceCLM_apply]; exact hr)
  simpa [submodularHalfspaceCLM_apply] using h

/-- Closed-form inverse step length for `submodularHalfspace π` from any interior point
`ybar < π ⬝ᵥ zbar`. -/
theorem invStepLength_submodularHalfspace {π : Ω → ℝ} {ybar : ℝ} {zbar : Ω → ℝ}
    (hy : ybar < π ⬝ᵥ zbar) (ry : ℝ) (rz : Ω → ℝ) :
    Optimization.LatticeFree.invStepLength (submodularHalfspace π) (ybar, zbar) (ry, rz) =
      max 0 ((ry - π ⬝ᵥ rz) / (π ⬝ᵥ zbar - ybar)) := by
  rw [submodularHalfspace_eq_clm]
  have h := Optimization.LatticeFree.invStepLength_halfspace_le (submodularHalfspaceCLM π)
    (b := 0) (xbar := (ybar, zbar))
    (by rw [submodularHalfspaceCLM_apply, sub_lt_zero]; exact hy) (ry, rz)
  simpa [submodularHalfspaceCLM_apply] using h

/-- **Submodular intersection cut on the generic mixing-knapsack set**: valid for all
`(y, β) ∈ P ∩ mixingKnapsackSet h p ε` and strictly violated at `(ybar, βbar)`. -/
theorem submodularIntersectionCut_mixingKnapsack_valid_and_violated {h p : Ω → ℝ} {ε : ℝ}
    {π : Ω → ℝ} (hπ : π ∈ epmSet h) {ybar : ℝ} {βbar : Ω → ℝ}
    (hlt : ybar < π ⬝ᵥ fun ω ↦ 1 - βbar ω) {P : Set (ℝ × (Ω → ℝ))} {J : Type*} [Fintype J]
    {ry : J → ℝ} {rβ : J → Ω → ℝ} {φ : J → (ℝ × (Ω → ℝ)) → ℝ}
    (hnn : ∀ q ∈ P, ∀ j, 0 ≤ φ j q)
    (hrep : ∀ q ∈ P, q = (ybar, βbar) + ∑ j, φ j q • (ry j, rβ j))
    (hqbar0 : ∀ j, φ j (ybar, βbar) = 0) :
    (∀ q ∈ P ∩ mixingKnapsackSet h p ε,
        1 ≤ ∑ j, max 0 ((ry j + π ⬝ᵥ rβ j) / ((π ⬝ᵥ fun ω ↦ 1 - βbar ω) - ybar)) * φ j q) ∧
      ∑ j, max 0 ((ry j + π ⬝ᵥ rβ j) / ((π ⬝ᵥ fun ω ↦ 1 - βbar ω) - ybar)) *
        φ j (ybar, βbar) < 1 := by
  let zbar : Ω → ℝ := fun ω ↦ 1 - βbar ω
  let T : (ℝ × (Ω → ℝ)) → (ℝ × (Ω → ℝ)) := fun q ↦ (q.1, fun ω ↦ 1 - q.2 ω)
  let P' : Set (ℝ × (Ω → ℝ)) := T '' P
  let r' : J → ℝ × (Ω → ℝ) := fun j ↦ (ry j, -rβ j)
  let φ' : J → (ℝ × (Ω → ℝ)) → ℝ := fun j q' ↦ φ j (q'.1, fun ω ↦ 1 - q'.2 ω)
  have hB : IsClosedConvexSFree (submodularHypercubeEpi h) (submodularHalfspace π) :=
    isClosedConvexSFree_submodularHalfspace hπ
  have hqbar_int : (ybar, zbar) ∈ interior (submodularHalfspace π) :=
    mem_interior_submodularHalfspace_iff.mpr hlt
  have hnn' : ∀ q' ∈ P', ∀ j, 0 ≤ φ' j q' := by
    rintro _ ⟨q, hqP, rfl⟩ j
    have hTT : (T q).1 = q.1 ∧ (fun ω ↦ 1 - (T q).2 ω) = q.2 :=
      ⟨rfl, funext fun ω ↦ by simp [T]⟩
    simpa [φ', hTT.1, hTT.2] using hnn q hqP j
  have hrep' : ∀ q' ∈ P', q' = (ybar, zbar) + ∑ j, φ' j q' • r' j := by
    rintro _ ⟨q, hqP, rfl⟩
    have hTT : (T q).1 = q.1 ∧ (fun ω ↦ 1 - (T q).2 ω) = q.2 :=
      ⟨rfl, funext fun ω ↦ by simp [T]⟩
    have hq_eq := hrep q hqP
    have hq1 : q.1 = ybar + ∑ j, φ j q * ry j := by
      have := congrArg Prod.fst hq_eq
      simpa [Prod.fst_sum, smul_eq_mul] using this
    have hq2 : q.2 = βbar + ∑ j, φ j q • rβ j := by
      have := congrArg Prod.snd hq_eq
      simpa [Prod.snd_sum] using this
    have hφ' : ∀ j, φ' j (T q) = φ j q := fun j ↦ by simp [φ', hTT.1, hTT.2]
    ext1
    · simpa [T, zbar, r', hφ', Prod.fst_sum, smul_eq_mul] using hq1
    · ext ω
      have hω : q.2 ω = βbar ω + ∑ j, φ j q * rβ j ω := by
        simpa [Finset.sum_apply, smul_eq_mul] using congrFun hq2 ω
      change 1 - q.2 ω = (1 - βbar ω) + (∑ j, φ' j (T q) • r' j).2 ω
      rw [Prod.snd_sum, Finset.sum_apply]
      simp only [Prod.smul_snd, r', hφ', Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg,
        Finset.sum_neg_distrib]
      rw [hω]
      ring
  have hqbar0' : ∀ j, φ' j (ybar, zbar) = 0 := fun j ↦ by
    have hz_eq : (fun ω ↦ 1 - zbar ω) = βbar := funext fun ω ↦ by simp [zbar]
    simpa [φ', hz_eq] using hqbar0 j
  have hcut := intersectionCut_valid_and_violated hB hqbar_int hnn' hrep' hqbar0'
  have hcoef : ∀ j,
      Optimization.LatticeFree.invStepLength (submodularHalfspace π) (ybar, zbar) (r' j) =
        max 0 ((ry j + π ⬝ᵥ rβ j) / (π ⬝ᵥ zbar - ybar)) := fun j ↦ by
    rw [invStepLength_submodularHalfspace hlt]
    congr 2
    rw [dotProduct_neg, sub_neg_eq_add]
  simp_rw [hcoef] at hcut
  refine ⟨fun q ⟨hqP, hqF⟩ ↦ ?_, by simp [hqbar0]⟩
  have hT_P : T q ∈ P' := ⟨q, hqP, rfl⟩
  have hT_epi : T q ∈ submodularHypercubeEpi h :=
    (mem_mixingKnapsackSet_iff_mem_submodularHypercubeEpi.mp hqF).2.1
  have hTT : (T q).1 = q.1 ∧ (fun ω ↦ 1 - (T q).2 ω) = q.2 :=
    ⟨rfl, funext fun ω ↦ by simp [T]⟩
  simpa [φ', hTT.1, hTT.2] using hcut.1 (T q) ⟨hT_P, hT_epi⟩

/-- **Submodular Intersection Cut Theorem**: valid for all deterministic MIP-feasible solutions
`(x, β)` of the non-recourse chance-constrained program on `P`, and strictly violated at the
fractional point `(xbar, βbar)`. -/
theorem submodularIntersectionCut_valid_and_violated {m n : Type*} [Fintype n]
    {X : Set (n → ℝ)} {A : Matrix m n ℝ} {b : Ω → m → ℝ} (i : m) (hb : ∀ ω, 0 ≤ b ω i)
    {p : Ω → ℝ} (hsum : ∑ ω, p ω = 1) {ε : ℝ} (hε : ε < 1) {π : Ω → ℝ}
    (hπ : π ∈ epmSet (fun ω ↦ b ω i)) {xbar : n → ℝ} {βbar : Ω → ℝ}
    (hlt : (A *ᵥ xbar) i < π ⬝ᵥ fun ω ↦ 1 - βbar ω) {P : Set ((n → ℝ) × (Ω → ℝ))}
    {J : Type*} [Fintype J] {rx : J → n → ℝ} {rβ : J → Ω → ℝ}
    {φ : J → ((n → ℝ) × (Ω → ℝ)) → ℝ} (hnn : ∀ q ∈ P, ∀ j, 0 ≤ φ j q)
    (hrep : ∀ q ∈ P, q = (xbar, βbar) + ∑ j, φ j q • (rx j, rβ j))
    (hqbar0 : ∀ j, φ j (xbar, βbar) = 0) :
    (∀ q ∈ P, IsDetEquivFeasible X (fun ω ↦ nonRecourseScenarioSet A (b ω)) p ε q.1 q.2 →
        1 ≤ ∑ j, max 0 ((A i ⬝ᵥ rx j + π ⬝ᵥ rβ j) /
          ((π ⬝ᵥ fun ω ↦ 1 - βbar ω) - A i ⬝ᵥ xbar)) * φ j q) ∧
      ∑ j, max 0 ((A i ⬝ᵥ rx j + π ⬝ᵥ rβ j) /
        ((π ⬝ᵥ fun ω ↦ 1 - βbar ω) - A i ⬝ᵥ xbar)) * φ j (xbar, βbar) < 1 := by
  let h : Ω → ℝ := fun ω ↦ b ω i
  let zbar : Ω → ℝ := fun ω ↦ 1 - βbar ω
  let T : ((n → ℝ) × (Ω → ℝ)) → (ℝ × (Ω → ℝ)) := fun q ↦ ((A *ᵥ q.1) i, fun ω ↦ 1 - q.2 ω)
  let ybar : ℝ := (A *ᵥ xbar) i
  let r' : J → ℝ × (Ω → ℝ) := fun j ↦ (A i ⬝ᵥ rx j, -rβ j)
  have hB : IsClosedConvexSFree (submodularHypercubeEpi h) (submodularHalfspace π) :=
    isClosedConvexSFree_submodularHalfspace hπ
  have hqbar_int : (ybar, zbar) ∈ interior (submodularHalfspace π) :=
    mem_interior_submodularHalfspace_iff.mpr hlt
  have hAi_mul : ∀ x : n → ℝ, (A *ᵥ x) i = A i ⬝ᵥ x := fun _ ↦ rfl
  have hT_congr : ∀ q ∈ P,
      T q = (ybar, zbar) + ∑ j, φ j q • r' j := fun q hqP ↦ by
    have hq_eq := hrep q hqP
    have hx_eq : q.1 = xbar + ∑ j, φ j q • rx j := by
      have := congrArg Prod.fst hq_eq
      simpa [Prod.fst_sum] using this
    have hβ_eq : q.2 = βbar + ∑ j, φ j q • rβ j := by
      have := congrArg Prod.snd hq_eq
      simpa [Prod.snd_sum] using this
    ext1
    · change (A *ᵥ q.1) i = ybar + (∑ j, φ j q • r' j).1
      rw [hx_eq, Matrix.mulVec_add, Pi.add_apply, Prod.fst_sum]
      simp only [ybar, r', Prod.smul_fst, smul_eq_mul, hAi_mul]
      congr 1
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_left_comm _ _ _
    · ext ω
      have hω : q.2 ω = βbar ω + ∑ j, φ j q * rβ j ω := by
        simpa [Finset.sum_apply, smul_eq_mul] using congrFun hβ_eq ω
      change 1 - q.2 ω = (1 - βbar ω) + (∑ j, φ j q • r' j).2 ω
      rw [Prod.snd_sum, Finset.sum_apply]
      simp only [Prod.smul_snd, r', Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg,
        Finset.sum_neg_distrib]
      rw [hω]
      ring
  refine ⟨fun q hqP hfeas ↦ ?_, by simp [hqbar0]⟩
  have hT_epi : T q ∈ submodularHypercubeEpi h :=
    isDetEquivFeasible_nonRecourse_mem_submodularHypercubeEpi hb hsum hε hfeas
  rw [isClosedConvexSFree_iff] at hB
  have hvalid := Optimization.LatticeFree.intersectionCut_valid_of_conic hB.1 hB.2.1 hB.2.2
    hqbar_int (r := r') (hnn q hqP) (by simpa only [← hT_congr q hqP] using hT_epi)
  have hcoef : ∀ j,
      Optimization.LatticeFree.invStepLength (submodularHalfspace π) (ybar, zbar) (r' j) =
        max 0 ((A i ⬝ᵥ rx j + π ⬝ᵥ rβ j) / (π ⬝ᵥ zbar - A i ⬝ᵥ xbar)) := fun j ↦ by
    rw [invStepLength_submodularHalfspace hlt, hAi_mul, dotProduct_neg, sub_neg_eq_add]
  simpa only [hcoef, zbar] using hvalid

/-- Corollary of `submodularIntersectionCut_valid_and_violated` triggered directly by
`(A *ᵥ xbar) i < extendedEnvFn (fun ω ↦ b ω i) (1 - βbar)`. -/
theorem submodularIntersectionCut_of_lt_extendedEnvFn {m n : Type*} [Fintype n]
    {X : Set (n → ℝ)} {A : Matrix m n ℝ} {b : Ω → m → ℝ} (i : m) (hb : ∀ ω, 0 ≤ b ω i)
    {p : Ω → ℝ} (hsum : ∑ ω, p ω = 1) {ε : ℝ} (hε : ε < 1) {xbar : n → ℝ} {βbar : Ω → ℝ}
    (hlt : (A *ᵥ xbar) i < extendedEnvFn (fun ω ↦ b ω i) (fun ω ↦ 1 - βbar ω))
    {P : Set ((n → ℝ) × (Ω → ℝ))} {J : Type*} [Fintype J] {rx : J → n → ℝ} {rβ : J → Ω → ℝ}
    {φ : J → ((n → ℝ) × (Ω → ℝ)) → ℝ} (hnn : ∀ q ∈ P, ∀ j, 0 ≤ φ j q)
    (hrep : ∀ q ∈ P, q = (xbar, βbar) + ∑ j, φ j q • (rx j, rβ j))
    (hqbar0 : ∀ j, φ j (xbar, βbar) = 0) :
    ∃ π ∈ epmSet (fun ω ↦ b ω i),
      extendedEnvFn (fun ω ↦ b ω i) (fun ω ↦ 1 - βbar ω) = π ⬝ᵥ (fun ω ↦ 1 - βbar ω) ∧
      (∀ q ∈ P, IsDetEquivFeasible X (fun ω ↦ nonRecourseScenarioSet A (b ω)) p ε q.1 q.2 →
        1 ≤ ∑ j, max 0 ((A i ⬝ᵥ rx j + π ⬝ᵥ rβ j) /
          ((π ⬝ᵥ fun ω ↦ 1 - βbar ω) - A i ⬝ᵥ xbar)) * φ j q) ∧
      ∑ j, max 0 ((A i ⬝ᵥ rx j + π ⬝ᵥ rβ j) /
        ((π ⬝ᵥ fun ω ↦ 1 - βbar ω) - A i ⬝ᵥ xbar)) * φ j (xbar, βbar) < 1 := by
  obtain ⟨π, -, hπ_epm, hdot⟩ :=
    exists_extremePoint_epmSet_dotProduct_eq_extendedEnvFn hb (fun ω ↦ 1 - βbar ω)
  have hlt_π : (A *ᵥ xbar) i < π ⬝ᵥ fun ω ↦ 1 - βbar ω := hdot ▸ hlt
  have hcut := submodularIntersectionCut_valid_and_violated (X := X) i hb hsum hε hπ_epm hlt_π
    hnn hrep hqbar0
  exact ⟨π, hπ_epm, hdot, hcut.1, hcut.2⟩

end SubmodularHalfspace

end Papers.arxiv_2609_33946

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

public import PaperLib.Optimization.Combinatorial.ExtendedEnvelope
public import Papers.arxiv_2609_33946.ChanceProblem

/-!
# Scenario-Requirement Submodular Function, Extended Polymatroid, and Extended Envelope

Formalizes Sections 4.2.1 and 4.2.2 of Soumya Ranjan Pathy and Hamed Rahimian, *An Intersection
Cutting Plane Algorithm for Chance-Constrained Programs with Finite Support* (`arXiv:2609.33946v1`),
covering:

- **Scenario-requirement set function**: `submodularReqFn`,
  `submodularReqHyperFn`, Boolean-hypercube epigraph bridge `submodularHypercubeEpi` for
  Eq. (8), and Proposition 4.1 (`isSubmodular_submodularReqFn`,
  together with the sharpness counterexample `exists_not_isSubmodular_submodularReqFn_fin_two` when
  nonnegativity fails).
- **Extended polymatroid and extended envelope**: `epmSet`
  (Definition 4.1, Eq. (10)), `extendedEnvFn` (Definition 4.2, Eq. (11)),
  and Proposition 4.2 (convexity, continuity, Boolean agreement, and the unit-cube
  epigraph hull `mem_convexHull_hypercubeEpigraph_submodularReqFn_iff`).

## Main declarations (in `namespace Papers.arxiv_2609_33946`)

- `submodularReqFn`, `submodularReqHyperFn`, `submodularHypercubeEpi`,
  `isSubmodular_submodularReqFn`, `exists_not_isSubmodular_submodularReqFn_fin_two`.
- `epmSet`, `mem_epmSet_iff_hypercube`, `epmSet_eq_extendedPolymatroid`, `extendedEnvFn`,
  `extendedEnvFn_eq_lovaszExtension`, `continuous_extendedEnvFn`, `convexOn_extendedEnvFn`,
  `extendedEnvFn_eq_of_isBinary`, `mem_convexHull_hypercubeEpigraph_submodularReqFn_iff`,
  `exists_mem_epigraph_extendedEnvFn_notMem_convexHull`.

## Formalization Notes

Documents and resolves Discrepancy 1 in `main_R0.tex` (`arXiv:2609.33946v1`): missing $[0, 1]^N$
box restriction in Proposition 4.2(3) (`main_R0.tex:450`)
(`exists_mem_epigraph_extendedEnvFn_notMem_convexHull`).
-/

public section

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2609_33946

open Optimization.Combinatorial

/-! ### Section 4.2.1: Scenario-Requirement Submodular Set Function -/

section SubmodularReqFn

variable {Ω : Type*}

/-- Scenario-requirement set function `S ↦ max_{ω ∈ S} h ω` (with `∅ ↦ 0`). -/
noncomputable def submodularReqFn (h : Ω → ℝ) (S : Finset Ω) : ℝ := by
  classical exact if hS : S.Nonempty then S.sup' hS h else 0

lemma submodularReqFn_def (h : Ω → ℝ) (S : Finset Ω) :
    submodularReqFn h S = by classical exact if hS : S.Nonempty then S.sup' hS h else 0 := by
  rw [submodularReqFn]

@[simp, grind =]
lemma submodularReqFn_empty (h : Ω → ℝ) : submodularReqFn h ∅ = 0 := by
  classical simp [submodularReqFn_def]

lemma submodularReqFn_of_nonempty (h : Ω → ℝ) {S : Finset Ω} (hS : S.Nonempty) :
    submodularReqFn h S = S.sup' hS h := by
  classical simp [submodularReqFn_def, hS]

@[simp, grind =]
lemma submodularReqFn_singleton (h : Ω → ℝ) (ω : Ω) : submodularReqFn h {ω} = h ω := by
  rw [submodularReqFn_of_nonempty h (Finset.singleton_nonempty ω), Finset.sup'_singleton]

/-- Every member's value `h ω` bounds `submodularReqFn h S` from below. -/
theorem le_submodularReqFn_of_mem (h : Ω → ℝ) {S : Finset Ω} {ω : Ω} (hω : ω ∈ S) :
    h ω ≤ submodularReqFn h S := by
  rw [submodularReqFn_of_nonempty h ⟨ω, hω⟩]
  exact Finset.le_sup' h hω

/-- When `0 ≤ h`, `submodularReqFn h S` is always nonnegative. -/
theorem submodularReqFn_nonneg {h : Ω → ℝ} (hh : ∀ ω, 0 ≤ h ω) (S : Finset Ω) :
    0 ≤ submodularReqFn h S := by
  by_cases hS : S.Nonempty
  · obtain ⟨ω, hω⟩ := hS
    exact (hh ω).trans (le_submodularReqFn_of_mem h hω)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, submodularReqFn_empty]

/-- For `0 ≤ y`, `submodularReqFn h S ≤ y` holds iff `h ω ≤ y` for every `ω ∈ S`. -/
theorem submodularReqFn_le_iff {h : Ω → ℝ} {S : Finset Ω} {y : ℝ} (hy : 0 ≤ y) :
    submodularReqFn h S ≤ y ↔ ∀ ω ∈ S, h ω ≤ y := by
  by_cases hS : S.Nonempty
  · rw [submodularReqFn_of_nonempty h hS, Finset.sup'_le_iff]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, submodularReqFn_empty]
    simp [hy]

/-- When `0 ≤ h`, `submodularReqFn h` is monotone with respect to subset inclusion. -/
theorem monotone_submodularReqFn {h : Ω → ℝ} (hh : ∀ ω, 0 ≤ h ω) :
    Monotone (submodularReqFn h) := by
  intro S T hST
  by_cases hS : S.Nonempty
  · rw [submodularReqFn_of_nonempty h hS, Finset.sup'_le_iff]
    intro x hx
    exact le_submodularReqFn_of_mem h (hST hx)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, submodularReqFn_empty]
    exact submodularReqFn_nonneg hh T

/-- Insertion formula for `submodularReqFn h` when `0 ≤ h`. -/
theorem submodularReqFn_insert [DecidableEq Ω] {h : Ω → ℝ} (hh : ∀ ω, 0 ≤ h ω) (ω : Ω)
    (S : Finset Ω) :
    submodularReqFn h (insert ω S) = max (h ω) (submodularReqFn h S) := by
  by_cases hS : S.Nonempty
  · rw [submodularReqFn_of_nonempty h (Finset.insert_nonempty ω S),
      submodularReqFn_of_nonempty h hS, Finset.sup'_insert]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    change submodularReqFn h {ω} = max (h ω) (submodularReqFn h ∅)
    rw [submodularReqFn_singleton, submodularReqFn_empty, max_eq_left (hh ω)]

/-- **Submodularity of the scenario-requirement function**: when `0 ≤ h ω` for all `ω`,
`submodularReqFn h` satisfies `TauCeti.IsSubmodular`. -/
theorem isSubmodular_submodularReqFn [DecidableEq Ω] {h : Ω → ℝ} (hh : ∀ ω, 0 ≤ h ω) :
    TauCeti.IsSubmodular (submodularReqFn h) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro U V hUV ω _
  rw [marginalReturn_def, marginalReturn_def, submodularReqFn_insert hh,
    submodularReqFn_insert hh, ← max_sub_sub_right, ← max_sub_sub_right, sub_self, sub_self]
  exact max_le_max (sub_le_sub_left (monotone_submodularReqFn hh hUV) (h ω)) le_rfl

/-- Sharpness of the nonnegativity hypothesis on `h`: when `h` takes negative values on `Fin 2`,
`submodularReqFn h` fails to be submodular. -/
theorem exists_not_isSubmodular_submodularReqFn_fin_two :
    ∃ h : Fin 2 → ℝ, ¬ TauCeti.IsSubmodular (submodularReqFn h) := by
  let h : Fin 2 → ℝ := ![(-1 : ℝ), -1]
  refine ⟨h, fun hsub ↦ ?_⟩
  have hbad := hsub.apply ({0} : Finset (Fin 2)) {1}
  have hu : ({0} : Finset (Fin 2)) ⊔ {1} = {0, 1} := by decide
  have hi : ({0} : Finset (Fin 2)) ⊓ {1} = ∅ := by decide
  rw [hu, hi] at hbad
  have h01 : submodularReqFn h {0, 1} = -1 := by
    rw [submodularReqFn_of_nonempty h (by decide),
      Finset.sup'_insert (H := Finset.singleton_nonempty 1)]
    simp [h]
  rw [h01, submodularReqFn_empty, submodularReqFn_singleton, submodularReqFn_singleton] at hbad
  norm_num [h] at hbad

/-- Hypercube evaluation `z ↦ submodularReqFn h {ω | z ω = 1}` of the scenario-requirement
function. -/
noncomputable def submodularReqHyperFn [Fintype Ω] (h z : Ω → ℝ) : ℝ := by
  classical exact submodularReqFn h (Finset.univ.filter fun ω ↦ z ω = 1)

lemma submodularReqHyperFn_def [Fintype Ω] (h z : Ω → ℝ) :
    submodularReqHyperFn h z =
      by classical exact submodularReqFn h (Finset.univ.filter fun ω ↦ z ω = 1) := by
  rw [submodularReqHyperFn]

@[simp, grind =]
lemma submodularReqHyperFn_zero [Fintype Ω] (h : Ω → ℝ) :
    submodularReqHyperFn h 0 = 0 := by
  classical
  simp [submodularReqHyperFn_def]

lemma submodularReqHyperFn_indicator [Fintype Ω] [DecidableEq Ω] (h : Ω → ℝ) (S : Finset Ω) :
    submodularReqHyperFn h (fun ω ↦ if ω ∈ S then 1 else 0) = submodularReqFn h S := by
  classical
  have hfilt : (Finset.univ : Finset Ω).filter (fun ω ↦ (if ω ∈ S then (1 : ℝ) else 0) = 1) =
      S := by
    ext ω; by_cases hω : ω ∈ S <;> simp [hω]
  simp only [submodularReqHyperFn_def]
  rw [hfilt]

/-- `(y, z)`-coordinate epigraph of `submodularReqFn h` over the Boolean hypercube `{0, 1}^Ω`,
obtained by swapping `hypercubeEpigraph (submodularReqFn h)` to `(y, z) : ℝ × (Ω → ℝ)`. -/
noncomputable def submodularHypercubeEpi [Fintype Ω] (h : Ω → ℝ) : Set (ℝ × (Ω → ℝ)) :=
  Prod.swap '' hypercubeEpigraph (submodularReqFn h)

lemma submodularHypercubeEpi_def [Fintype Ω] (h : Ω → ℝ) :
    submodularHypercubeEpi h = Prod.swap '' hypercubeEpigraph (submodularReqFn h) := by
  rw [submodularHypercubeEpi]

@[simp, grind =]
lemma mem_submodularHypercubeEpi_iff [Fintype Ω] {h : Ω → ℝ} {q : ℝ × (Ω → ℝ)} :
    q ∈ submodularHypercubeEpi h ↔
      (∀ ω, Optimization.IsBinary (q.2 ω)) ∧ submodularReqHyperFn h q.2 ≤ q.1 := by
  classical
  rw [submodularHypercubeEpi_def, Set.mem_image]
  constructor
  · rintro ⟨⟨z, y⟩, hmem, hswap⟩
    rcases q with ⟨qy, qz⟩
    cases hswap
    rw [mem_hypercubeEpigraph_iff] at hmem
    refine ⟨fun ω ↦ hmem.1 ω, ?_⟩
    simpa [submodularReqHyperFn_def] using hmem.2
  · rintro ⟨hbin, hle⟩
    refine ⟨(q.2, q.1), ?_, rfl⟩
    rw [mem_hypercubeEpigraph_iff]
    exact ⟨fun ω ↦ hbin ω, by simpa [submodularReqHyperFn_def] using hle⟩

/-- Exact correspondence between `mixingKnapsackSet h p ε` and `submodularHypercubeEpi h` under
the enforcement change of variables `z ω = 1 - β ω`. -/
theorem mem_mixingKnapsackSet_iff_mem_submodularHypercubeEpi [Fintype Ω] {h p : Ω → ℝ} {ε : ℝ}
    {y : ℝ} {β : Ω → ℝ} :
    (y, β) ∈ mixingKnapsackSet h p ε ↔
      0 ≤ y ∧ (y, fun ω ↦ 1 - β ω) ∈ submodularHypercubeEpi h ∧ ∑ ω, p ω * β ω ≤ ε := by
  classical
  rw [mem_mixingKnapsackSet_iff, mem_submodularHypercubeEpi_iff]
  refine ⟨fun ⟨hy, hbin, himp, hbudget⟩ ↦ ⟨hy, ⟨fun ω ↦ (hbin ω).one_sub, ?_⟩, hbudget⟩,
    fun ⟨hy, ⟨hbin, hreq⟩, hbudget⟩ ↦ ⟨hy, fun ω ↦ ?_, fun ω h0 ↦ ?_, hbudget⟩⟩
  · rw [submodularReqHyperFn_def, submodularReqFn_le_iff hy]
    intro ω hω
    have h0 : β ω = 0 := by
      have h1 := (Finset.mem_filter.mp hω).2
      linarith
    exact himp ω h0
  · simpa using (hbin ω).one_sub
  · rw [submodularReqHyperFn_def, submodularReqFn_le_iff hy] at hreq
    exact hreq ω (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, by simp [h0]⟩)

/-- Every feasible solution `(x, β)` of the deterministic MIP reformulation on non-recourse
polyhedra maps `(a ⬝ᵥ x, 1 - β)` into `submodularHypercubeEpi (fun ω ↦ b ω i)` when `0 ≤ b ω i`,
`∑ ω, p ω = 1`, and `ε < 1`. -/
theorem isDetEquivFeasible_nonRecourse_mem_submodularHypercubeEpi {m n : Type*} [Fintype n]
    [Fintype Ω] {X : Set (n → ℝ)} {A : Matrix m n ℝ} {b : Ω → m → ℝ} {i : m}
    (hb : ∀ ω, 0 ≤ b ω i) {p : Ω → ℝ} (hsum : ∑ ω, p ω = 1) {ε : ℝ} (hε : ε < 1)
    {x : n → ℝ} {β : Ω → ℝ}
    (hfeas : IsDetEquivFeasible X (fun ω ↦ nonRecourseScenarioSet A (b ω)) p ε x β) :
    ((A *ᵥ x) i, fun ω ↦ 1 - β ω) ∈ submodularHypercubeEpi (fun ω ↦ b ω i) := by
  classical
  rw [isDetEquivFeasible_iff] at hfeas
  obtain ⟨-, hbin, himp, hbudget⟩ := hfeas
  have hex_zero : ∃ ω₀, β ω₀ = 0 := by
    by_contra hnone
    push Not at hnone
    have hall1 : ∀ ω, β ω = 1 := fun ω ↦ (hbin ω).eq_one_of_ne_zero (hnone ω)
    have h1 : ∑ ω, p ω * β ω = 1 := by simp [hall1, hsum]
    linarith
  obtain ⟨ω₀, hω₀⟩ := hex_zero
  have hy_nn : 0 ≤ (A *ᵥ x) i := (hb ω₀).trans ((mem_nonRecourseScenarioSet_iff.mp (himp ω₀ hω₀)) i)
  rw [mem_submodularHypercubeEpi_iff]
  refine ⟨fun ω ↦ (hbin ω).one_sub, ?_⟩
  rw [submodularReqHyperFn_def, submodularReqFn_le_iff hy_nn]
  intro ω hω
  have h0 : β ω = 0 := by
    have h1 := (Finset.mem_filter.mp hω).2
    linarith
  exact (mem_nonRecourseScenarioSet_iff.mp (himp ω h0)) i

end SubmodularReqFn

/-! ### Section 4.2.2: Extended Polymatroid and Extended Envelope -/

section ExtendedPolymatroidAndEnvelope

variable {Ω : Type*} [Fintype Ω]

/-- Extended polymatroid `EPM_f = {π ∈ ℝ^Ω | π ⬝ᵥ z ≤ f(z), ∀ z ∈ {0, 1}^Ω}` of
`submodularReqFn h`. -/
def epmSet (h : Ω → ℝ) : Set (Ω → ℝ) :=
  {π | ∀ z : Ω → ℝ, (∀ ω, Optimization.IsBinary (z ω)) → π ⬝ᵥ z ≤ submodularReqHyperFn h z}

lemma epmSet_def (h : Ω → ℝ) :
    epmSet h =
      {π | ∀ z : Ω → ℝ,
        (∀ ω, Optimization.IsBinary (z ω)) → π ⬝ᵥ z ≤ submodularReqHyperFn h z} := by
  rw [epmSet]

@[simp, grind =]
lemma mem_epmSet_iff_hypercube {h : Ω → ℝ} {π : Ω → ℝ} :
    π ∈ epmSet h ↔
      ∀ z : Ω → ℝ, (∀ ω, Optimization.IsBinary (z ω)) → π ⬝ᵥ z ≤ submodularReqHyperFn h z := by
  rw [epmSet_def]; rfl

/-- `epmSet h` coincides identically with `extendedPolymatroid (submodularReqFn h)`. -/
theorem epmSet_eq_extendedPolymatroid (h : Ω → ℝ) :
    epmSet h = extendedPolymatroid (submodularReqFn h) := by
  classical
  ext π
  rw [mem_epmSet_iff_hypercube, mem_extendedPolymatroid_iff]
  constructor
  · intro hmem S
    let z : Ω → ℝ := fun ω ↦ if ω ∈ S then 1 else 0
    have hz_bin : ∀ ω, Optimization.IsBinary (z ω) := fun ω ↦ by
      dsimp only [z]; split_ifs <;> simp
    have hdot : π ⬝ᵥ z = ∑ ω ∈ S, π ω := by
      simp only [dotProduct, z, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    have hf : submodularReqHyperFn h z = submodularReqFn h S := submodularReqHyperFn_indicator h S
    simpa only [hdot, hf] using hmem z hz_bin
  · intro hmem z hz_bin
    set S : Finset Ω := Finset.univ.filter fun ω ↦ z ω = 1
    have hdot : π ⬝ᵥ z = ∑ ω ∈ S, π ω := by
      rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not (p := fun ω ↦ z ω = 1)]
      have h1 : ∑ ω ∈ S, π ω * z ω = ∑ ω ∈ S, π ω := Finset.sum_congr rfl fun ω hω ↦ by
        rw [(Finset.mem_filter.mp hω).2, mul_one]
      have h0 : ∑ ω ∈ Finset.univ.filter (fun ω ↦ ¬ z ω = 1), π ω * z ω = 0 :=
        Finset.sum_eq_zero fun ω hω ↦ by
          have hz0 : z ω = 0 := (hz_bin ω).eq_zero_of_ne_one (Finset.mem_filter.mp hω).2
          rw [hz0, mul_zero]
      change ∑ ω ∈ S, π ω * z ω + ∑ ω ∈ Finset.univ.filter (fun ω ↦ ¬ z ω = 1), π ω * z ω =
        ∑ ω ∈ S, π ω
      rw [h1, h0, add_zero]
    rw [hdot, submodularReqHyperFn_def]
    exact hmem S

/-- `epmSet h` is convex. -/
theorem convex_epmSet (h : Ω → ℝ) : Convex ℝ (epmSet h) := by
  rw [epmSet_eq_extendedPolymatroid]
  exact convex_extendedPolymatroid (submodularReqFn h)

/-- Extended envelope `EE_f(z) = sup_{π ∈ ext(EPM_f)} π ⬝ᵥ z`. -/
noncomputable def extendedEnvFn (h z : Ω → ℝ) : ℝ :=
  sSup ((fun π : Ω → ℝ ↦ π ⬝ᵥ z) '' Set.extremePoints ℝ (epmSet h))

lemma extendedEnvFn_def (h z : Ω → ℝ) :
    extendedEnvFn h z =
      sSup ((fun π : Ω → ℝ ↦ π ⬝ᵥ z) '' Set.extremePoints ℝ (epmSet h)) := by
  rw [extendedEnvFn]

@[simp, grind =]
lemma extendedEnvFn_zero (h : Ω → ℝ) : extendedEnvFn h 0 = 0 := by
  rw [extendedEnvFn_def, epmSet_eq_extendedPolymatroid]
  simpa [extendedEnvelope_def, dotProduct] using extendedEnvelope_zero (submodularReqFn h)

/-- `extendedEnvFn h z` equals `extendedEnvelope (submodularReqFn h) z`. -/
theorem extendedEnvFn_eq_extendedEnvelope (h z : Ω → ℝ) :
    extendedEnvFn h z = extendedEnvelope (submodularReqFn h) z := by
  rw [extendedEnvFn_def, epmSet_eq_extendedPolymatroid, extendedEnvelope_def]
  simp only [dotProduct, mul_comm]

/-- **Extended-envelope–Lovász identity**: when `0 ≤ h`, `extendedEnvFn h z` coincides with
`lovaszExtension (submodularReqFn h) z` for every (possibly signed) vector `z : Ω → ℝ`. -/
theorem extendedEnvFn_eq_lovaszExtension {h : Ω → ℝ} (hh : ∀ ω, 0 ≤ h ω) (z : Ω → ℝ) :
    extendedEnvFn h z = lovaszExtension (submodularReqFn h) z := by
  classical
  rw [extendedEnvFn_eq_extendedEnvelope]
  exact extendedEnvelope_eq_lovaszExtension (submodularReqFn_empty h)
    (isSubmodular_submodularReqFn hh) z

/-- When `0 ≤ h`, `extendedEnvFn h z` is attained at an extreme point `π ∈ ext(EPM_f)`. -/
theorem isGreatest_extendedEnvFn {h : Ω → ℝ} (hh : ∀ ω, 0 ≤ h ω) (z : Ω → ℝ) :
    IsGreatest ((fun π : Ω → ℝ ↦ π ⬝ᵥ z) '' Set.extremePoints ℝ (epmSet h))
      (extendedEnvFn h z) := by
  classical
  rw [epmSet_eq_extendedPolymatroid, extendedEnvFn_eq_lovaszExtension hh]
  simpa only [dotProduct, mul_comm] using
    isGreatest_extendedEnvelope (submodularReqFn_empty h) (isSubmodular_submodularReqFn hh) z

/-- Existence of a supporting vector `π ∈ Set.extremePoints ℝ (epmSet h)` (and hence `π ∈ epmSet h`)
attaining `extendedEnvFn h z = π ⬝ᵥ z`. -/
theorem exists_extremePoint_epmSet_dotProduct_eq_extendedEnvFn {h : Ω → ℝ}
    (hh : ∀ ω, 0 ≤ h ω) (z : Ω → ℝ) :
    ∃ π ∈ Set.extremePoints ℝ (epmSet h), π ∈ epmSet h ∧ extendedEnvFn h z = π ⬝ᵥ z := by
  obtain ⟨π, hπ_ext, hdot⟩ := (isGreatest_extendedEnvFn hh z).1
  exact ⟨π, hπ_ext, hπ_ext.1, hdot.symm⟩

/-- Piecewise-linear finite maximum representation of `extendedEnvFn h` over greedy vectors. -/
theorem extendedEnvFn_eq_sup'_greedyVec [DecidableEq Ω] {h : Ω → ℝ} (hh : ∀ ω, 0 ≤ h ω)
    (z : Ω → ℝ) :
    extendedEnvFn h z =
      (Finset.univ : Finset (Fin (Fintype.card Ω) ≃ Ω)).sup'
        ⟨(Fintype.equivFin Ω).symm, Finset.mem_univ _⟩
        (fun σ ↦ z ⬝ᵥ greedyVec (submodularReqFn h) σ) := by
  rw [extendedEnvFn_eq_lovaszExtension hh]
  simpa only [dotProduct] using
    lovaszExtension_eq_sup'_greedyVec (submodularReqFn_empty h) (isSubmodular_submodularReqFn hh) z

/-- When `0 ≤ h`, `extendedEnvFn h` is continuous on `Ω → ℝ`. -/
theorem continuous_extendedEnvFn {h : Ω → ℝ} (hh : ∀ ω, 0 ≤ h ω) :
    Continuous (extendedEnvFn h) := by
  classical
  have heq : extendedEnvFn h = lovaszExtension (submodularReqFn h) :=
    funext (extendedEnvFn_eq_lovaszExtension hh)
  rw [heq]
  exact continuous_lovaszExtension (submodularReqFn_empty h) (isSubmodular_submodularReqFn hh)

/-- When `0 ≤ h`, `extendedEnvFn h` is convex on `Ω → ℝ`. -/
theorem convexOn_extendedEnvFn {h : Ω → ℝ} (hh : ∀ ω, 0 ≤ h ω) :
    ConvexOn ℝ Set.univ (extendedEnvFn h) := by
  classical
  have heq : extendedEnvFn h = lovaszExtension (submodularReqFn h) :=
    funext (extendedEnvFn_eq_lovaszExtension hh)
  rw [heq]
  exact (isSubmodular_submodularReqFn hh).convexOn_lovaszExtension (submodularReqFn_empty h)

/-- On every Boolean vector `z ∈ {0, 1}^Ω`, `extendedEnvFn h z` agrees with
`submodularReqHyperFn h z`. -/
theorem extendedEnvFn_eq_of_isBinary {h : Ω → ℝ} (hh : ∀ ω, 0 ≤ h ω)
    {z : Ω → ℝ} (hz : ∀ ω, Optimization.IsBinary (z ω)) :
    extendedEnvFn h z = submodularReqHyperFn h z := by
  classical
  set S : Finset Ω := Finset.univ.filter fun ω ↦ z ω = 1
  have hz_ind : z = fun ω ↦ if ω ∈ S then 1 else 0 := by
    ext ω
    rcases hz ω with h0 | h1
    · have hnot : ω ∉ S := by simp [S, h0]
      simp [hnot, h0]
    · have hmem : ω ∈ S := by simp [S, h1]
      simp [hmem, h1]
  rw [extendedEnvFn_eq_lovaszExtension hh, hz_ind,
    lovaszExtension_indicator_of_map_empty (submodularReqFn_empty h),
    submodularReqHyperFn_indicator]

/-- Box-repaired convex hull characterization for the Boolean-hypercube epigraph of
`submodularReqFn h`: `(z, y) ∈ convexHull ℝ (hypercubeEpigraph (submodularReqFn h))` if and only
if `z ∈ [0, 1]^Ω` and `extendedEnvFn h z ≤ y`. -/
theorem mem_convexHull_hypercubeEpigraph_submodularReqFn_iff {h : Ω → ℝ}
    (hh : ∀ ω, 0 ≤ h ω) {z : Ω → ℝ} {y : ℝ} :
    (z, y) ∈ convexHull ℝ (hypercubeEpigraph (submodularReqFn h)) ↔
      (∀ ω, 0 ≤ z ω ∧ z ω ≤ 1) ∧ extendedEnvFn h z ≤ y := by
  classical
  rw [extendedEnvFn_eq_lovaszExtension hh]
  exact mem_convexHull_hypercubeEpigraph_iff (submodularReqFn_empty h)
    (isSubmodular_submodularReqFn hh)

/-- **Discrepancy 1 counterexample**: the unboxed global epigraph `{q | extendedEnvFn h q.1 ≤ q.2}`
strictly contains `convexHull ℝ (hypercubeEpigraph (submodularReqFn h))` even when `0 ≤ h` and
`h` is ordered (`h 0 ≥ h 1`): on `Fin 2` with `h = ![1, 1]`, `((2, 0), extendedEnvFn h (2, 0))` lies
in the global epigraph but outside the convex hull. -/
theorem exists_mem_epigraph_extendedEnvFn_notMem_convexHull :
    ∃ (h : Fin 2 → ℝ) (q : (Fin 2 → ℝ) × ℝ),
      (∀ ω, 0 ≤ h ω) ∧ h 1 ≤ h 0 ∧
      extendedEnvFn h q.1 ≤ q.2 ∧
      q ∉ convexHull ℝ (hypercubeEpigraph (submodularReqFn h)) ∧
      {p : (Fin 2 → ℝ) × ℝ | extendedEnvFn h p.1 ≤ p.2} ≠
        convexHull ℝ (hypercubeEpigraph (submodularReqFn h)) := by
  let h : Fin 2 → ℝ := ![(1 : ℝ), 1]
  have hh : ∀ ω, 0 ≤ h ω := fun ω ↦ by fin_cases ω <;> norm_num [h]
  have hord : h 1 ≤ h 0 := by norm_num [h]
  let q : (Fin 2 → ℝ) × ℝ := (![(2 : ℝ), 0], extendedEnvFn h ![2, 0])
  have hq_not : q ∉ convexHull ℝ (hypercubeEpigraph (submodularReqFn h)) := by
    intro hmem
    have hbox := ((mem_convexHull_hypercubeEpigraph_submodularReqFn_iff hh).mp hmem).1 0
    norm_num [q] at hbox
  have hne : {p : (Fin 2 → ℝ) × ℝ | extendedEnvFn h p.1 ≤ p.2} ≠
      convexHull ℝ (hypercubeEpigraph (submodularReqFn h)) := by
    intro heq
    apply hq_not
    rw [← heq]
    exact show extendedEnvFn h q.1 ≤ q.2 from le_rfl
  exact ⟨h, q, hh, hord, le_rfl, hq_not, hne⟩

end ExtendedPolymatroidAndEnvelope

end Papers.arxiv_2609_33946

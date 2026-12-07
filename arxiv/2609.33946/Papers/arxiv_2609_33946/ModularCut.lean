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
# Modular Intersection Cuts and Probability Covers

Formalizes Section 4.3 and Remark 6.1 of Soumya Ranjan Pathy and Hamed Rahimian,
*An Intersection Cutting Plane Algorithm for Chance-Constrained Programs with Finite Support*
(`arXiv:2609.33946v1`), covering:

- **Supermodular and modular set functions (`IsSupermodular`, `IsModularSetFn`)**: lattice
  definitions, union-intersection identity `isModularSetFn_iff_add_eq`, and additive finite-sum
  modularity `isModularSetFn_finsetSum`.
- **Probability covers**: `IsProbCover`, `IsMinimalProbCover`,
  minimal-cover containment `exists_isMinimalProbCover_subset`, and logical forcing lemmas
  (`cover_forcing_of_mixingKnapsack`, `cover_forcing_of_isDetEquivFeasible`).
- **Modular coverage function (Eq. (14), Proposition 4.3)**: `modularCoverFn`,
  `modularCoverHyperFn`, `isModularSetFn_modularCoverFn`, and collapse of the Lovász extension /
  extended envelope to a linear functional (`lovaszExtension_modularCoverFn`,
  `extendedEnvelope_modularCoverFn`).
- **Cover $S$-free set and modular intersection cuts**: `coverHalfspace`, `coverProdHalfspace`,
  `isClosedConvexSFree_coverHalfspace`, `invStepLength_coverProdHalfspace`,
  `modularIntersectionCut_mixingKnapsack_valid_and_violated`, and
  `modularIntersectionCut_valid_and_violated`.

## Main declarations (in `namespace Papers.arxiv_2609_33946`)

- `IsSupermodular`, `IsModularSetFn`, `isModularSetFn_iff_add_eq`.
- `IsProbCover`, `IsMinimalProbCover`, `exists_isMinimalProbCover_subset`,
  `cover_forcing_of_mixingKnapsack`, `cover_forcing_of_isDetEquivFeasible`.
- `modularCoverFn`, `modularCoverHyperFn`, `isModularSetFn_modularCoverFn`,
  `lovaszExtension_modularCoverFn`, `extendedEnvelope_modularCoverFn`.
- `coverHalfspace`, `coverProdHalfspace`, `isClosedConvexSFree_coverHalfspace`,
  `isClosedConvexSFree_coverProdHalfspace_detEquiv`, `invStepLength_coverProdHalfspace`,
  `modularIntersectionCut_mixingKnapsack_valid_and_violated`,
  `modularIntersectionCut_valid_and_violated`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_33946

open Optimization.Combinatorial

/-! ### Supermodular and Modular Set Functions -/

section Modularity

variable {K L : Type*}

/-- Supermodularity on a lattice: `f a + f b ≤ f (a ⊔ b) + f (a ⊓ b)` for all `a, b`. -/
def IsSupermodular [Add K] [LE K] [Lattice L] (f : L → K) : Prop :=
  ∀ a b, f a + f b ≤ f (a ⊔ b) + f (a ⊓ b)

lemma isSupermodular_def [Add K] [LE K] [Lattice L] (f : L → K) :
    IsSupermodular f = ∀ a b, f a + f b ≤ f (a ⊔ b) + f (a ⊓ b) := by
  rw [IsSupermodular]

@[simp, grind =]
lemma isSupermodular_iff [Add K] [LE K] [Lattice L] {f : L → K} :
    IsSupermodular f ↔ ∀ a b, f a + f b ≤ f (a ⊔ b) + f (a ⊓ b) := by
  rw [IsSupermodular]

/-- Modularity on a lattice: both submodular and supermodular. -/
def IsModularSetFn [Add K] [LE K] [Lattice L] (f : L → K) : Prop :=
  TauCeti.IsSubmodular f ∧ IsSupermodular f

lemma isModularSetFn_def [Add K] [LE K] [Lattice L] (f : L → K) :
    IsModularSetFn f = (TauCeti.IsSubmodular f ∧ IsSupermodular f) := by
  rw [IsModularSetFn]

@[simp, grind =]
lemma isModularSetFn_iff [Add K] [LE K] [Lattice L] {f : L → K} :
    IsModularSetFn f ↔ TauCeti.IsSubmodular f ∧ IsSupermodular f := by
  rw [IsModularSetFn]

/-- A function on a lattice into a partially ordered additive type is modular iff
`f (a ⊔ b) + f (a ⊓ b) = f a + f b` for all `a, b`. -/
theorem isModularSetFn_iff_add_eq [Add K] [PartialOrder K] [Lattice L] {f : L → K} :
    IsModularSetFn f ↔ ∀ a b, f (a ⊔ b) + f (a ⊓ b) = f a + f b := by
  refine ⟨fun ⟨hsub, hsup⟩ a b ↦ le_antisymm (hsub.apply a b) (hsup a b), fun heq ↦ ⟨?_, ?_⟩⟩
  · rw [TauCeti.isSubmodular_def]
    intro a b
    exact (heq a b).le
  · intro a b
    exact (heq a b).ge

/-- Constant set functions are modular. -/
theorem isModularSetFn_const [Add K] [Preorder K] [Lattice L] (c : K) :
    IsModularSetFn (fun _ : L ↦ c) :=
  ⟨TauCeti.isSubmodular_const c, fun _ _ ↦ le_rfl⟩

/-- Finite sums of fixed vertex weights are modular set functions on `Finset V`. -/
theorem isModularSetFn_finsetSum {V : Type*} [DecidableEq V] [AddCommMonoid K] [Preorder K]
    (w : V → K) :
    IsModularSetFn (fun S : Finset V ↦ ∑ v ∈ S, w v) :=
  ⟨TauCeti.isSubmodular_finsetSum w,
    fun S T ↦ ge_of_eq (Finset.sum_union_inter (s₁ := S) (s₂ := T))⟩

/-- Marginal return characterization of modularity on `Finset Ω`: a function into a linearly ordered
abelian group is modular iff every marginal return `marginalReturn f ω S` (`ω ∉ S`) equals
`f {ω} - f ∅`. -/
theorem isModularSetFn_iff_marginalReturn_const {Ω : Type*} [DecidableEq Ω] [AddCommGroup K]
    [PartialOrder K] {f : Finset Ω → K} :
    IsModularSetFn f ↔ ∀ {S : Finset Ω} {ω : Ω}, ω ∉ S → marginalReturn f ω S = f {ω} - f ∅ := by
  constructor
  · intro hmod S ω hω
    have heq := (isModularSetFn_iff_add_eq.mp hmod) S {ω}
    have hsup : S ⊔ {ω} = insert ω S := by
      ext x; simp [Finset.mem_insert]
    have hinf : S ⊓ {ω} = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro hx rfl
      exact hω hx
    rw [hsup, hinf] at heq
    rw [marginalReturn_def, sub_eq_sub_iff_add_eq_add]
    calc f (insert ω S) + f ∅ = f S + f {ω} := heq
      _ = f {ω} + f S := add_comm _ _
  · intro hmar
    rw [isModularSetFn_iff_add_eq]
    intro A B
    have hmar_empty_sub (C : Finset Ω) :
        f C - f ∅ = ∑ ω ∈ C, (f {ω} - f ∅) := by
      induction C using Finset.induction_on with
      | empty => simp
      | @insert ω C hω ih =>
        rw [Finset.sum_insert hω, ← ih]
        have hstep := hmar hω
        rw [marginalReturn_def] at hstep
        rw [← hstep]
        abel
    have hAB := hmar_empty_sub (A ⊔ B)
    have hAiB := hmar_empty_sub (A ⊓ B)
    have hA := hmar_empty_sub A
    have hB := hmar_empty_sub B
    have hsum := (Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun ω ↦ f {ω} - f ∅))
    change ∑ ω ∈ A ⊔ B, (f {ω} - f ∅) + ∑ ω ∈ A ⊓ B, (f {ω} - f ∅) =
      ∑ ω ∈ A, (f {ω} - f ∅) + ∑ ω ∈ B, (f {ω} - f ∅) at hsum
    rw [← hAB, ← hAiB, ← hA, ← hB] at hsum
    exact eq_of_sub_eq_zero (sub_eq_zero.mpr (by
      have h0 := congrArg (· + (f ∅ + f ∅)) hsum
      abel_nf at h0
      exact h0))

end Modularity

/-! ### Section 4.3.1: Probability Covers and Modular Coverage Function -/

section ProbabilityCovers

variable {Ω : Type*}

/-- **Probability cover**: a scenario subset `K : Finset Ω` whose
total probability mass strictly exceeds the violation budget `ε`. -/
def IsProbCover (p : Ω → ℝ) (ε : ℝ) (K : Finset Ω) : Prop :=
  ε < ∑ ω ∈ K, p ω

lemma isProbCover_def (p : Ω → ℝ) (ε : ℝ) (K : Finset Ω) :
    IsProbCover p ε K = (ε < ∑ ω ∈ K, p ω) := by
  rw [IsProbCover]

@[simp, grind =]
lemma isProbCover_iff {p : Ω → ℝ} {ε : ℝ} {K : Finset Ω} :
    IsProbCover p ε K ↔ ε < ∑ ω ∈ K, p ω := by
  rw [IsProbCover]

/-- Any superset of a probability cover remains a probability cover when `p ≥ 0`. -/
theorem IsProbCover.mono {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {ε : ℝ} {K₁ K₂ : Finset Ω}
    (hcov : IsProbCover p ε K₁) (hsub : K₁ ⊆ K₂) :
    IsProbCover p ε K₂ :=
  hcov.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hp ω)

/-- **Minimal probability cover**: a probability cover having no proper
subset that is itself a probability cover. -/
def IsMinimalProbCover (p : Ω → ℝ) (ε : ℝ) (K : Finset Ω) : Prop :=
  IsProbCover p ε K ∧ ∀ K' ⊂ K, ¬ IsProbCover p ε K'

lemma isMinimalProbCover_def (p : Ω → ℝ) (ε : ℝ) (K : Finset Ω) :
    IsMinimalProbCover p ε K = (IsProbCover p ε K ∧ ∀ K' ⊂ K, ¬ IsProbCover p ε K') := by
  rw [IsMinimalProbCover]

@[simp, grind =]
lemma isMinimalProbCover_iff {p : Ω → ℝ} {ε : ℝ} {K : Finset Ω} :
    IsMinimalProbCover p ε K ↔ IsProbCover p ε K ∧ ∀ K' ⊂ K, ¬ IsProbCover p ε K' := by
  rw [IsMinimalProbCover]

/-- Under nonnegative probabilities `p ≥ 0`, `K` is a minimal probability cover iff `K` is a cover
and deleting any single `ω ∈ K` reduces its probability mass to at most `ε`. -/
theorem isMinimalProbCover_iff_forall_erase_le [DecidableEq Ω] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {ε : ℝ} {K : Finset Ω} :
    IsMinimalProbCover p ε K ↔ IsProbCover p ε K ∧ ∀ ω ∈ K, ∑ ω' ∈ K.erase ω, p ω' ≤ ε := by
  refine ⟨fun ⟨hcov, hmin⟩ ↦ ⟨hcov, fun ω hω ↦ not_lt.mp (hmin (K.erase ω)
      (Finset.erase_ssubset hω))⟩, fun ⟨hcov, herase⟩ ↦ ⟨hcov, fun K' hK' hcov' ↦ ?_⟩⟩
  obtain ⟨ω, hωK, hωK'⟩ := Finset.exists_of_ssubset hK'
  have hsub : K' ⊆ K.erase ω := Finset.subset_erase.mpr ⟨hK'.subset, hωK'⟩
  have hle : ∑ ω' ∈ K', p ω' ≤ ∑ ω' ∈ K.erase ω, p ω' :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω' _ _ ↦ hp ω'
  exact absurd (hcov'.trans_le hle) (not_lt.mpr (herase ω hωK))

/-- Every probability cover contains a minimal probability cover. -/
theorem exists_isMinimalProbCover_subset {p : Ω → ℝ} {ε : ℝ} {K : Finset Ω}
    (hcov : IsProbCover p ε K) :
    ∃ K' ⊆ K, IsMinimalProbCover p ε K' := by
  classical
  let 𝒞 : Finset (Finset Ω) := K.powerset.filter (IsProbCover p ε)
  have hK_mem : K ∈ 𝒞 := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self K, hcov⟩
  obtain ⟨K', hK'_mem, hK'_min⟩ := Finset.exists_min_image 𝒞 Finset.card ⟨K, hK_mem⟩
  have hK'_sub : K' ⊆ K := Finset.mem_powerset.mp (Finset.mem_filter.mp hK'_mem).1
  have hK'_cov : IsProbCover p ε K' := (Finset.mem_filter.mp hK'_mem).2
  refine ⟨K', hK'_sub, hK'_cov, fun K'' hK'' hcov'' ↦ ?_⟩
  have hK''_mem : K'' ∈ 𝒞 :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hK''.subset.trans hK'_sub), hcov''⟩
  exact not_lt_of_ge (hK'_min K'' hK''_mem) (Finset.card_lt_card hK'')

/-- Core cover forcing lemma: for any binary vector `β ∈ {0, 1}^Ω` satisfying the knapsack budget
`∑ ω, p ω * β ω ≤ ε` with `p ≥ 0`, every probability cover `K` enforces at least one `ω ∈ K` to
have `β ω = 0`, equivalently `1 ≤ ∑ ω ∈ K, (1 - β ω)` and `∑ ω ∈ K, β ω ≤ K.card - 1`. -/
theorem cover_forcing_of_sum_le [Fintype Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {ε : ℝ}
    {K : Finset Ω} (hcov : IsProbCover p ε K) {β : Ω → ℝ}
    (hbin : ∀ ω, Optimization.IsBinary (β ω)) (hbudget : ∑ ω, p ω * β ω ≤ ε) :
    (∃ ω ∈ K, β ω = 0) ∧ 1 ≤ ∑ ω ∈ K, (1 - β ω) ∧ ∑ ω ∈ K, β ω ≤ (K.card : ℝ) - 1 := by
  have hex : ∃ ω ∈ K, β ω = 0 := by
    by_contra hnone
    push Not at hnone
    have hall1 : ∀ ω ∈ K, β ω = 1 := fun ω hω ↦ (hbin ω).eq_one_of_ne_zero (hnone ω hω)
    have hle_sum : ∑ ω ∈ K, p ω ≤ ∑ ω, p ω * β ω := by
      calc ∑ ω ∈ K, p ω = ∑ ω ∈ K, p ω * β ω :=
            Finset.sum_congr rfl fun ω hω ↦ by rw [hall1 ω hω, mul_one]
        _ ≤ ∑ ω, p ω * β ω :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K) fun ω _ _ ↦
              mul_nonneg (hp ω) (hbin ω).nonneg
    rw [isProbCover_iff] at hcov
    linarith
  obtain ⟨ω₀, hω₀K, hω₀⟩ := hex
  have hnn : ∀ ω ∈ K, 0 ≤ 1 - β ω := fun ω _ ↦ sub_nonneg.mpr (hbin ω).le_one
  have hone : 1 ≤ ∑ ω ∈ K, (1 - β ω) := by
    have hsingle := Finset.single_le_sum hnn hω₀K
    simpa [hω₀] using hsingle
  have hsum_sub : ∑ ω ∈ K, (1 - β ω) = (K.card : ℝ) - ∑ ω ∈ K, β ω := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ⟨⟨ω₀, hω₀K, hω₀⟩, hone, by linarith⟩

/-- Cover forcing for `mixingKnapsackSet h p ε`. -/
theorem cover_forcing_of_mixingKnapsack [Fintype Ω] {h p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {ε : ℝ}
    {K : Finset Ω} (hcov : IsProbCover p ε K) {y : ℝ} {β : Ω → ℝ}
    (hmem : (y, β) ∈ mixingKnapsackSet h p ε) :
    (∃ ω ∈ K, β ω = 0) ∧ 1 ≤ ∑ ω ∈ K, (1 - β ω) ∧ ∑ ω ∈ K, β ω ≤ (K.card : ℝ) - 1 :=
  cover_forcing_of_sum_le hp hcov (mem_mixingKnapsackSet_iff.mp hmem).2.1
    (mem_mixingKnapsackSet_iff.mp hmem).2.2.2

/-- Cover forcing for deterministic logical MIP feasible points `IsDetEquivFeasible`. -/
theorem cover_forcing_of_isDetEquivFeasible [Fintype Ω] {n : Type*} {X : Set (n → ℝ)}
    {P : Ω → Set (n → ℝ)} {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {ε : ℝ} {K : Finset Ω}
    (hcov : IsProbCover p ε K) {x : n → ℝ} {β : Ω → ℝ}
    (hfeas : IsDetEquivFeasible X P p ε x β) :
    (∃ ω ∈ K, β ω = 0) ∧ 1 ≤ ∑ ω ∈ K, (1 - β ω) ∧ ∑ ω ∈ K, β ω ≤ (K.card : ℝ) - 1 := by
  rw [isDetEquivFeasible_iff] at hfeas
  exact cover_forcing_of_sum_le hp hcov hfeas.2.1 hfeas.2.2.2

/-- Modular coverage set function (Eq. (14)): `f_K(S) = ∑ ω ∈ S, 1_{ω ∈ K}`,
equal to `|(S ∩ K)|` on subsets of `Ω`. -/
noncomputable def modularCoverFn (K S : Finset Ω) : ℝ := by
  classical exact ∑ ω ∈ S, if ω ∈ K then (1 : ℝ) else 0

lemma modularCoverFn_def (K S : Finset Ω) :
    modularCoverFn K S = by classical exact ∑ ω ∈ S, if ω ∈ K then (1 : ℝ) else 0 := by
  rw [modularCoverFn]

@[simp, grind =]
lemma modularCoverFn_empty (K : Finset Ω) : modularCoverFn K ∅ = 0 := by
  classical simp [modularCoverFn_def]

private lemma modularCoverFn_eq_sum [DecidableEq Ω] (K : Finset Ω) :
    modularCoverFn K = fun S : Finset Ω ↦ ∑ ω ∈ S, if ω ∈ K then (1 : ℝ) else 0 := by
  ext S
  rw [modularCoverFn_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : ω ∈ K <;> simp only [h, ↓reduceIte]

lemma modularCoverFn_eq_card_inter [DecidableEq Ω] (K S : Finset Ω) :
    modularCoverFn K S = ((S ∩ K).card : ℝ) := by
  rw [modularCoverFn_eq_sum]
  simp only [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Boolean-hypercube linear evaluation `f_K(z) = ∑ ω ∈ K, z ω` from Eq. (14).
-/
def modularCoverHyperFn (K : Finset Ω) (z : Ω → ℝ) : ℝ :=
  ∑ ω ∈ K, z ω

lemma modularCoverHyperFn_def (K : Finset Ω) (z : Ω → ℝ) :
    modularCoverHyperFn K z = ∑ ω ∈ K, z ω := by
  rw [modularCoverHyperFn]

@[simp, grind =]
lemma modularCoverHyperFn_zero (K : Finset Ω) : modularCoverHyperFn K 0 = 0 := by
  simp [modularCoverHyperFn_def]

/-- Evaluating `modularCoverHyperFn K` on the `{0, 1}`-indicator of `S` recovers
`modularCoverFn K S`. -/
theorem modularCoverHyperFn_indicator [DecidableEq Ω] (K S : Finset Ω) :
    modularCoverHyperFn K (fun ω ↦ if ω ∈ S then 1 else 0) = modularCoverFn K S := by
  rw [modularCoverHyperFn_def, modularCoverFn_eq_card_inter, Finset.sum_ite_mem,
    Finset.inter_comm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Marginal returns of `modularCoverFn K`: adding `ω ∉ S` increases `modularCoverFn K` by `1` if
`ω ∈ K` and `0` otherwise (`main_R0.tex`, Proof of Proposition 4.3). -/
theorem marginalReturn_modularCoverFn_of_notMem [DecidableEq Ω] (K : Finset Ω) {S : Finset Ω}
    {ω : Ω} (hω : ω ∉ S) :
    marginalReturn (modularCoverFn K) ω S = if ω ∈ K then (1 : ℝ) else 0 := by
  rw [marginalReturn_def, modularCoverFn_eq_sum]
  dsimp only
  rw [Finset.sum_insert hω, add_sub_cancel_right]

/-- **Modularity of `f_K`**: `modularCoverFn K` is both submodular and
supermodular on `Finset Ω`. -/
theorem isModularSetFn_modularCoverFn [DecidableEq Ω] (K : Finset Ω) :
    IsModularSetFn (modularCoverFn K) := by
  rw [modularCoverFn_eq_sum]
  exact isModularSetFn_finsetSum (fun ω ↦ if ω ∈ K then (1 : ℝ) else 0)

/-- Greedy vector of `modularCoverFn K`: every extreme point of `EPM_{f_K}` is the indicator vector
`fun ω ↦ if ω ∈ K then 1 else 0`. -/
theorem greedyVec_modularCoverFn [DecidableEq Ω] (K : Finset Ω) {n : ℕ} (σ : Fin n ≃ Ω) :
    greedyVec (modularCoverFn K) σ = fun ω ↦ if ω ∈ K then (1 : ℝ) else 0 := by
  rw [modularCoverFn_eq_sum]
  exact greedyVec_finsetSum (fun ω ↦ if ω ∈ K then (1 : ℝ) else 0) σ

/-- **Linearity of the Lovász extension**: for any `z : Ω → ℝ`,
`lovaszExtension (modularCoverFn K) z = ∑ ω ∈ K, z ω`. -/
theorem lovaszExtension_modularCoverFn [Fintype Ω] (K : Finset Ω) (z : Ω → ℝ) :
    lovaszExtension (modularCoverFn K) z = ∑ ω ∈ K, z ω := by
  classical
  rw [modularCoverFn_eq_sum, lovaszExtension_finsetSum]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- **Linearity of the extended envelope**: for any `z : Ω → ℝ`,
`extendedEnvelope (modularCoverFn K) z = ∑ ω ∈ K, z ω`. -/
theorem extendedEnvelope_modularCoverFn [Fintype Ω] (K : Finset Ω) (z : Ω → ℝ) :
    extendedEnvelope (modularCoverFn K) z = ∑ ω ∈ K, z ω := by
  classical
  rw [extendedEnvelope_eq_lovaszExtension (modularCoverFn_empty K)
    (isModularSetFn_modularCoverFn K).1, lovaszExtension_modularCoverFn]

end ProbabilityCovers

/-! ### Section 4.3.2: Cover S-Free Set and Modular Intersection Cuts -/

section ModularHalfspace

variable {Ω : Type*}

private def coverHalfspaceCLM (K : Finset Ω) : (Ω → ℝ) →L[ℝ] ℝ :=
  -∑ ω ∈ K, ContinuousLinearMap.proj ω

private lemma coverHalfspaceCLM_apply (K : Finset Ω) (β : Ω → ℝ) :
    coverHalfspaceCLM K β = -∑ ω ∈ K, β ω := by
  simp [coverHalfspaceCLM]

/-- Closed cover half-space `\mathcal{H}_K = {β ∈ ℝ^Ω | ∑_{ω ∈ K} β ω ≥ |K| - 1}`. -/
def coverHalfspace (K : Finset Ω) : Set (Ω → ℝ) :=
  {β | (K.card : ℝ) - 1 ≤ ∑ ω ∈ K, β ω}

lemma coverHalfspace_def (K : Finset Ω) :
    coverHalfspace K = {β | (K.card : ℝ) - 1 ≤ ∑ ω ∈ K, β ω} := by
  rw [coverHalfspace]

@[simp, grind =]
lemma mem_coverHalfspace_iff {K : Finset Ω} {β : Ω → ℝ} :
    β ∈ coverHalfspace K ↔ (K.card : ℝ) - 1 ≤ ∑ ω ∈ K, β ω := by
  rw [coverHalfspace_def]; rfl

private lemma coverHalfspace_eq_clm (K : Finset Ω) :
    coverHalfspace K = {β | coverHalfspaceCLM K β ≤ 1 - (K.card : ℝ)} := by
  ext β
  rw [mem_coverHalfspace_iff, Set.mem_ofPred_eq, coverHalfspaceCLM_apply]
  constructor <;> intro h <;> linarith

/-- `coverHalfspace K` is closed. -/
theorem isClosed_coverHalfspace (K : Finset Ω) : IsClosed (coverHalfspace K) := by
  rw [coverHalfspace_eq_clm]
  exact isClosed_le (coverHalfspaceCLM K).continuous continuous_const

/-- `coverHalfspace K` is convex. -/
theorem convex_coverHalfspace (K : Finset Ω) : Convex ℝ (coverHalfspace K) := by
  rw [coverHalfspace_eq_clm]
  exact (convex_Iic (1 - (K.card : ℝ))).linear_preimage (coverHalfspaceCLM K).toLinearMap

/-- Interior characterization of `coverHalfspace K`: `β ∈ interior (coverHalfspace K)` iff
`(K.card : ℝ) - 1 < ∑ ω ∈ K, β ω`. -/
@[simp]
theorem mem_interior_coverHalfspace_iff {K : Finset Ω} {β : Ω → ℝ} :
    β ∈ interior (coverHalfspace K) ↔ (K.card : ℝ) - 1 < ∑ ω ∈ K, β ω := by
  by_cases hK : K.Nonempty
  · classical
    rw [coverHalfspace_eq_clm]
    constructor
    · intro hβ
      have hle : (K.card : ℝ) - 1 ≤ ∑ ω ∈ K, β ω :=
        mem_coverHalfspace_iff.mp ((coverHalfspace_eq_clm K).symm ▸ interior_subset hβ)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      obtain ⟨ω₀, hω₀⟩ := hK
      let d : Ω → ℝ := fun ω ↦ if ω = ω₀ then -1 else 0
      have hcont : Continuous fun t : ℝ ↦ β + t • d := by fun_prop
      have htend : Filter.Tendsto (fun t : ℝ ↦ β + t • d) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds β) := by
        simpa [zero_smul, add_zero] using
          (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      obtain ⟨t, ht_pos, ht_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Set.Ioi 0))
        (htend.eventually (mem_interior_iff_mem_nhds.mp hβ))).exists
      have ht0 : 0 < t := Set.mem_Ioi.mp ht_pos
      have hmem : coverHalfspaceCLM K (β + t • d) ≤ 1 - (K.card : ℝ) := ht_mem
      rw [coverHalfspaceCLM_apply] at hmem
      have hd : ∑ ω ∈ K, d ω = -1 := by
        simp [d, hω₀]
      have hsum : ∑ ω ∈ K, (β + t • d) ω = ∑ ω ∈ K, β ω + t * ∑ ω ∈ K, d ω := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      rw [hsum, hd, ← heq] at hmem
      linarith
    · intro hlt
      have hlt0 : coverHalfspaceCLM K β < 1 - (K.card : ℝ) := by
        rw [coverHalfspaceCLM_apply]; linarith
      exact interior_maximal (fun _ hx ↦ le_of_lt hx)
        (isOpen_lt (coverHalfspaceCLM K).continuous continuous_const) hlt0
  · rw [Finset.not_nonempty_iff_eq_empty.mp hK]
    have huniv : coverHalfspace (∅ : Finset Ω) = Set.univ := by
      ext x; simp [coverHalfspace_def]
    rw [huniv, interior_univ]
    simp

/-- **Cover $S$-free set in `β`-space**: for any probability cover `K`
under nonnegative `p`, `coverHalfspace K` is closed, convex, and $S$-free with respect to
`{β | (∀ ω, Optimization.IsBinary (β ω)) ∧ ∑ ω, p ω * β ω ≤ ε}`. -/
theorem isClosedConvexSFree_coverHalfspace [Fintype Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {ε : ℝ}
    {K : Finset Ω} (hcov : IsProbCover p ε K) :
    IsClosedConvexSFree
      {β : Ω → ℝ | (∀ ω, Optimization.IsBinary (β ω)) ∧ ∑ ω, p ω * β ω ≤ ε}
      (coverHalfspace K) := by
  rw [isClosedConvexSFree_iff]
  refine ⟨isClosed_coverHalfspace K, convex_coverHalfspace K, ?_⟩
  rw [Optimization.LatticeFree.isLatticeFreeOn_iff, Set.disjoint_left]
  rintro β hβ_int ⟨hbin, hbudget⟩
  rw [mem_interior_coverHalfspace_iff] at hβ_int
  have hle := (cover_forcing_of_sum_le hp hcov hbin hbudget).2.2
  linarith

/-- Product-space lift of `coverHalfspace K` to `E × (Ω → ℝ)`. -/
def coverProdHalfspace (E : Type*) (K : Finset Ω) : Set (E × (Ω → ℝ)) :=
  {q | q.2 ∈ coverHalfspace K}

lemma coverProdHalfspace_def (E : Type*) (K : Finset Ω) :
    coverProdHalfspace E K = {q | q.2 ∈ coverHalfspace K} := by
  rw [coverProdHalfspace]

@[simp, grind =]
lemma mem_coverProdHalfspace_iff {E : Type*} {K : Finset Ω} {q : E × (Ω → ℝ)} :
    q ∈ coverProdHalfspace E K ↔ (K.card : ℝ) - 1 ≤ ∑ ω ∈ K, q.2 ω := by
  rw [coverProdHalfspace_def]; rfl

private def coverProdCLM (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : Finset Ω) : (E × (Ω → ℝ)) →L[ℝ] ℝ :=
  (coverHalfspaceCLM K).comp (ContinuousLinearMap.snd ℝ E (Ω → ℝ))

private lemma coverProdCLM_apply (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : Finset Ω) (q : E × (Ω → ℝ)) :
    coverProdCLM E K q = -∑ ω ∈ K, q.2 ω := by
  simp [coverProdCLM, coverHalfspaceCLM_apply]

private lemma coverProdHalfspace_eq_clm (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (K : Finset Ω) :
    coverProdHalfspace E K = {q | coverProdCLM E K q ≤ 1 - (K.card : ℝ)} := by
  ext q
  rw [mem_coverProdHalfspace_iff, Set.mem_ofPred_eq, coverProdCLM_apply]
  constructor <;> intro h <;> linarith

/-- `coverProdHalfspace E K` is closed whenever `E` is a topological space. -/
theorem isClosed_coverProdHalfspace {E : Type*} [TopologicalSpace E] (K : Finset Ω) :
    IsClosed (coverProdHalfspace E K) := by
  have heq : coverProdHalfspace E K = Prod.snd ⁻¹' coverHalfspace K := by
    rw [coverProdHalfspace_def]; rfl
  rw [heq]
  exact (isClosed_coverHalfspace K).preimage continuous_snd

/-- `coverProdHalfspace E K` is convex on any real vector space `E`. -/
theorem convex_coverProdHalfspace {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Finset Ω) :
    Convex ℝ (coverProdHalfspace E K) :=
  (convex_coverHalfspace K).linear_preimage (LinearMap.snd ℝ E (Ω → ℝ))

/-- Interior characterization of `coverProdHalfspace E K`. -/
@[simp]
theorem mem_interior_coverProdHalfspace_iff {E : Type*} [TopologicalSpace E] {K : Finset Ω}
    {q : E × (Ω → ℝ)} :
    q ∈ interior (coverProdHalfspace E K) ↔ (K.card : ℝ) - 1 < ∑ ω ∈ K, q.2 ω := by
  have heq : coverProdHalfspace E K = Set.univ ×ˢ coverHalfspace K := by
    ext p; simp [mem_coverProdHalfspace_iff]
  simp only [heq, interior_prod_eq, interior_univ, Set.mem_prod, Set.mem_univ, true_and,
    mem_interior_coverHalfspace_iff]

/-- **Cover $S$-free set for `mixingKnapsackSet`**: for any probability
cover `K`, `coverProdHalfspace ℝ K` is closed, convex, and $S$-free with respect to
`mixingKnapsackSet h p ε`. -/
theorem isClosedConvexSFree_coverProdHalfspace_mixingKnapsack [Fintype Ω] (h : Ω → ℝ) {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {ε : ℝ} {K : Finset Ω} (hcov : IsProbCover p ε K) :
    IsClosedConvexSFree (mixingKnapsackSet h p ε) (coverProdHalfspace ℝ K) := by
  rw [isClosedConvexSFree_iff]
  refine ⟨isClosed_coverProdHalfspace K, convex_coverProdHalfspace K, ?_⟩
  rw [Optimization.LatticeFree.isLatticeFreeOn_iff, Set.disjoint_left]
  rintro ⟨y, β⟩ hq_int hq_F
  rw [mem_interior_coverProdHalfspace_iff] at hq_int
  have hle := (cover_forcing_of_mixingKnapsack hp hcov hq_F).2.2
  linarith

/-- **Cover $S$-free set for `IsDetEquivFeasible`**: for any
probability cover `K`, `coverProdHalfspace (n → ℝ) K` is closed, convex, and $S$-free with respect
to `{q | IsDetEquivFeasible X P p ε q.1 q.2}`. -/
theorem isClosedConvexSFree_coverProdHalfspace_detEquiv [Fintype Ω] {n : Type*} (X : Set (n → ℝ))
    (P : Ω → Set (n → ℝ)) {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {ε : ℝ} {K : Finset Ω}
    (hcov : IsProbCover p ε K) :
    IsClosedConvexSFree {q : (n → ℝ) × (Ω → ℝ) | IsDetEquivFeasible X P p ε q.1 q.2}
      (coverProdHalfspace (n → ℝ) K) := by
  rw [isClosedConvexSFree_iff]
  refine ⟨isClosed_coverProdHalfspace K, convex_coverProdHalfspace K, ?_⟩
  rw [Optimization.LatticeFree.isLatticeFreeOn_iff, Set.disjoint_left]
  rintro ⟨x, β⟩ hq_int hq_feas
  rw [mem_interior_coverProdHalfspace_iff] at hq_int
  have hle := (cover_forcing_of_isDetEquivFeasible hp hcov hq_feas).2.2
  linarith

/-- Infinite step length `⊤` for `coverProdHalfspace E K` when `0 ≤ ∑ ω ∈ K, rβ ω`. -/
theorem stepLength_coverProdHalfspace_of_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Finset Ω} {xbar : E} {βbar : Ω → ℝ}
    (hβ : (K.card : ℝ) - 1 ≤ ∑ ω ∈ K, βbar ω) {rx : E} {rβ : Ω → ℝ}
    (hr : 0 ≤ ∑ ω ∈ K, rβ ω) :
    Optimization.LatticeFree.stepLength (coverProdHalfspace E K) (xbar, βbar) (rx, rβ) = ⊤ := by
  rw [coverProdHalfspace_eq_clm]
  exact Optimization.LatticeFree.stepLength_halfspace_le_of_nonpos (coverProdCLM E K)
    (by rw [coverProdCLM_apply]; linarith) (by rw [coverProdCLM_apply]; exact neg_nonpos.mpr hr)

/-- Finite closed-form exit distance (Lemma 4.4, Eq. (15)) for
`coverProdHalfspace E K` when `∑ ω ∈ K, rβ ω < 0`. -/
theorem stepLength_coverProdHalfspace_of_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Finset Ω} {xbar : E} {βbar : Ω → ℝ}
    (hβ : (K.card : ℝ) - 1 ≤ ∑ ω ∈ K, βbar ω) {rx : E} {rβ : Ω → ℝ}
    (hr : ∑ ω ∈ K, rβ ω < 0) :
    Optimization.LatticeFree.stepLength (coverProdHalfspace E K) (xbar, βbar) (rx, rβ) =
      ENNReal.ofReal ((∑ ω ∈ K, βbar ω - ((K.card : ℝ) - 1)) / (-∑ ω ∈ K, rβ ω)) := by
  rw [coverProdHalfspace_eq_clm]
  have h := Optimization.LatticeFree.stepLength_halfspace_le_of_pos (coverProdCLM E K)
    (b := 1 - (K.card : ℝ)) (xbar := (xbar, βbar)) (r := (rx, rβ))
    (by rw [coverProdCLM_apply]; linarith) (by rw [coverProdCLM_apply]; exact neg_pos.mpr hr)
  rw [coverProdCLM_apply, coverProdCLM_apply] at h
  have hnum : (1 - (K.card : ℝ)) - (-∑ ω ∈ K, βbar ω) =
      ∑ ω ∈ K, βbar ω - ((K.card : ℝ) - 1) := by ring
  rwa [hnum] at h

/-- Closed-form inverse step length for `coverProdHalfspace E K` from any
interior point `(K.card : ℝ) - 1 < ∑ ω ∈ K, βbar ω`. -/
theorem invStepLength_coverProdHalfspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Finset Ω} {xbar : E} {βbar : Ω → ℝ}
    (hβ : (K.card : ℝ) - 1 < ∑ ω ∈ K, βbar ω) (rx : E) (rβ : Ω → ℝ) :
    Optimization.LatticeFree.invStepLength (coverProdHalfspace E K) (xbar, βbar) (rx, rβ) =
      max 0 ((∑ ω ∈ K, rβ ω) / (((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω)) := by
  rw [coverProdHalfspace_eq_clm]
  have h := Optimization.LatticeFree.invStepLength_halfspace_le (coverProdCLM E K)
    (b := 1 - (K.card : ℝ)) (xbar := (xbar, βbar))
    (by rw [coverProdCLM_apply]; linarith) (rx, rβ)
  rw [coverProdCLM_apply, coverProdCLM_apply] at h
  have hquot : (-∑ ω ∈ K, rβ ω) / (1 - (K.card : ℝ) - -∑ ω ∈ K, βbar ω) =
      (∑ ω ∈ K, rβ ω) / (((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω) := by
    have hden : 1 - (K.card : ℝ) - -∑ ω ∈ K, βbar ω = -(((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω) :=
      by ring
    rw [hden, neg_div_neg_eq]
  rwa [hquot] at h

/-- **Modular intersection cut on `mixingKnapsackSet h p ε`**: valid for all
`(y, β) ∈ P ∩ mixingKnapsackSet h p ε` and strictly violated at `(ybar, βbar)`. -/
theorem modularIntersectionCut_mixingKnapsack_valid_and_violated [Fintype Ω] {h p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {ε : ℝ} {K : Finset Ω} (hcov : IsProbCover p ε K) {ybar : ℝ}
    {βbar : Ω → ℝ} (hlt : (K.card : ℝ) - 1 < ∑ ω ∈ K, βbar ω) {P : Set (ℝ × (Ω → ℝ))}
    {J : Type*} [Fintype J] {ry : J → ℝ} {rβ : J → Ω → ℝ} {φ : J → (ℝ × (Ω → ℝ)) → ℝ}
    (hnn : ∀ q ∈ P, ∀ j, 0 ≤ φ j q)
    (hrep : ∀ q ∈ P, q = (ybar, βbar) + ∑ j, φ j q • (ry j, rβ j))
    (hqbar0 : ∀ j, φ j (ybar, βbar) = 0) :
    (∀ q ∈ P ∩ mixingKnapsackSet h p ε,
        1 ≤ ∑ j, max 0 ((∑ ω ∈ K, rβ j ω) / (((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω)) *
          φ j q) ∧
      ∑ j, max 0 ((∑ ω ∈ K, rβ j ω) / (((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω)) *
        φ j (ybar, βbar) < 1 := by
  have hB := isClosedConvexSFree_coverProdHalfspace_mixingKnapsack h hp hcov
  have hqbar_int : (ybar, βbar) ∈ interior (coverProdHalfspace ℝ K) :=
    mem_interior_coverProdHalfspace_iff.mpr hlt
  have hcut := intersectionCut_valid_and_violated hB hqbar_int hnn hrep hqbar0
  have hcoef : ∀ j,
      Optimization.LatticeFree.invStepLength (coverProdHalfspace ℝ K) (ybar, βbar)
        (ry j, rβ j) =
        max 0 ((∑ ω ∈ K, rβ j ω) / (((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω)) := fun j ↦
    invStepLength_coverProdHalfspace hlt (ry j) (rβ j)
  simpa only [hcoef] using hcut

/-- **Modular Intersection Cut Theorem (Theorem 4.2, Eq. (16))**: for any
chance-constrained scenario family `P : Ω → Set (n → ℝ)` (covering both non-recourse and recourse
models), nonnegative scenario probabilities `p`, and probability cover `K`, if
`∑_{ω ∈ K} βbar ω > |K| - 1`, then the modular intersection cut is valid for all
`IsDetEquivFeasible` solutions in `P` and strictly violated at `(xbar, βbar)`. -/
theorem modularIntersectionCut_valid_and_violated [Fintype Ω] {n : Type*} {X : Set (n → ℝ)}
    {P_scen : Ω → Set (n → ℝ)} {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {ε : ℝ} {K : Finset Ω}
    (hcov : IsProbCover p ε K) {xbar : n → ℝ} {βbar : Ω → ℝ}
    (hlt : (K.card : ℝ) - 1 < ∑ ω ∈ K, βbar ω) {P : Set ((n → ℝ) × (Ω → ℝ))}
    {J : Type*} [Fintype J] {rx : J → n → ℝ} {rβ : J → Ω → ℝ}
    {φ : J → ((n → ℝ) × (Ω → ℝ)) → ℝ} (hnn : ∀ q ∈ P, ∀ j, 0 ≤ φ j q)
    (hrep : ∀ q ∈ P, q = (xbar, βbar) + ∑ j, φ j q • (rx j, rβ j))
    (hqbar0 : ∀ j, φ j (xbar, βbar) = 0) :
    (∀ q ∈ P, IsDetEquivFeasible X P_scen p ε q.1 q.2 →
        1 ≤ ∑ j, max 0 ((∑ ω ∈ K, rβ j ω) / (((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω)) *
          φ j q) ∧
      ∑ j, max 0 ((∑ ω ∈ K, rβ j ω) / (((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω)) *
        φ j (xbar, βbar) < 1 := by
  have hB := isClosedConvexSFree_coverProdHalfspace_detEquiv X P_scen hp hcov
  have hqbar_int : (xbar, βbar) ∈ interior (coverProdHalfspace (n → ℝ) K) :=
    mem_interior_coverProdHalfspace_iff.mpr hlt
  have hcut := intersectionCut_valid_and_violated hB hqbar_int hnn hrep hqbar0
  have hcoef : ∀ j,
      Optimization.LatticeFree.invStepLength (coverProdHalfspace (n → ℝ) K) (xbar, βbar)
        (rx j, rβ j) =
        max 0 ((∑ ω ∈ K, rβ j ω) / (((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω)) := fun j ↦
    invStepLength_coverProdHalfspace hlt (rx j) (rβ j)
  refine ⟨fun q hqP hfeas ↦ ?_, by simpa only [hcoef] using hcut.2⟩
  simpa only [hcoef] using hcut.1 q ⟨hqP, hfeas⟩

end ModularHalfspace

end Papers.arxiv_2609_33946

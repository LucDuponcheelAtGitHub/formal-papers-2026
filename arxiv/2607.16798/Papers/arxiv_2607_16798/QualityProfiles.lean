module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Fasano, C. Piermarini, M. Roma,
   "Benchmarking Optimization Algorithms with Quality Profiles and Test Set Profiles",
   arXiv:2607.16798, https://arxiv.org/abs/2607.16798. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QualityProfile

/-!
# Quality Profiles for Smooth Optimization

Formalization of Section 2 and Section 2.1 of Fasano, Piermarini, and Roma (`arXiv:2607.16798`),
establishing the mathematical properties of weak, strong, power-scaled, and monotone-reparametrized
quality profiles for benchmarking continuous optimization solvers under standard Lean axioms:

- Reference objective value choices (`minSolverObj`, `scaledMinSolverObj`, `meanSolverObj`) and
  basic boundary and monotonicity properties of weak and strong quality profiles (Definition 2.1).
- Affine invariance under positive rescaling `y ↦ a * y + b` (`a > 0`, Lemma 2.2).
- Monotonicity on `[0, 1]` (Lemma 2.3).
- Sharp completion threshold `τ_M` (Lemma 2.4) together with a concrete counterexample showing
  necessity of the strict positive gap `f_L^{(p)} < f^{(p)}(x_0^{(p)})` (recorded in
  `README.md#formalization-notes`).
- Power-exponent compression/expansion (Observation 2.5) and subinterval/unit ranking invariance
  with respect to `(r₁, r₂)` (Lemma 2.6).
- Base-10 logarithmic accuracy bounds and digit interpretations (Section 2.1).
- Solver-set independence for exogenous reference values versus reference-set dependence
  (Lemma 2.7).
- Precision-level correspondence with data-profile asymptotes (Observation 2.8), area under the
  quality profile curve (Observation 2.9), general monotone reparametrizations `(φ₁, φ₂)`, and
  the pairwise separation integral objective (Observation 2.10).
-/

public section

namespace Papers.arxiv_2607_16798

open Optimization

/-! ### Section 2: Definitions, Reference Objective Values, and Preliminary Properties -/

section DefinitionsAndBasics

variable {σ ι : Type*} (P : Finset ι) (solves : σ → ι → Prop)
  (fVal : σ → ι → ℝ) (fInit fRef : ι → ℝ)

/-- Weak quality profile `Q_s(τ)` of solver `s` over benchmark problem set `P` at relative
tolerance `τ`. -/
noncomputable def weakQualityProfile (s : σ) (τ : ℝ) : ℝ :=
  Optimization.qualityProfile P solves fVal fInit fRef s τ

theorem weakQualityProfile_def (s : σ) (τ : ℝ) :
    weakQualityProfile P solves fVal fInit fRef s τ =
      Optimization.qualityProfile P solves fVal fInit fRef s τ := by
  unfold weakQualityProfile; rfl

/-- Strong quality profile of solver `s` relative to solver suite `S` and problem set `P`,
using the worst solved objective `max_{t ∈ S} f_t^{(p)}(x^*)` in place of `f^{(p)}(x_0^{(p)})`. -/
noncomputable def strongQualityProfile (S : Finset σ) (s : σ) (τ : ℝ) : ℝ :=
  Optimization.strongQualityProfile P solves fVal fRef S s τ

theorem strongQualityProfile_def (S : Finset σ) (s : σ) (τ : ℝ) :
    strongQualityProfile P solves fVal fRef S s τ =
      Optimization.strongQualityProfile P solves fVal fRef S s τ := by
  unfold strongQualityProfile; rfl

/-- Power-scaled quality profile `[Q_s(τ^{r₁})]^{r₂}` with positive exponents `r₁, r₂`. -/
noncomputable def scaledQualityProfilePaper (r₁ r₂ : ℝ) (s : σ) (τ : ℝ) : ℝ :=
  Optimization.scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s τ

theorem scaledQualityProfilePaper_def (r₁ r₂ : ℝ) (s : σ) (τ : ℝ) :
    scaledQualityProfilePaper P solves fVal fInit fRef r₁ r₂ s τ =
      Optimization.scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s τ := by
  unfold scaledQualityProfilePaper; rfl

/-- Monotone-reparametrized quality profile `φ₂(Q_s(φ₁(τ)))`. -/
noncomputable def reparamQualityProfilePaper (φ₁ φ₂ : ℝ → ℝ) (s : σ) (τ : ℝ) : ℝ :=
  Optimization.reparamQualityProfile P solves fVal fInit fRef φ₁ φ₂ s τ

theorem reparamQualityProfilePaper_def (φ₁ φ₂ : ℝ → ℝ) (s : σ) (τ : ℝ) :
    reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ =
      Optimization.reparamQualityProfile P solves fVal fInit fRef φ₁ φ₂ s τ := by
  unfold reparamQualityProfilePaper; rfl

/-- Area under the power-scaled quality profile curve `[Q_s(τ^{r₁})]^{r₂}` on `[0, 1]`. -/
noncomputable def areaUnderQualityProfile (r₁ r₂ : ℝ) (s : σ) : ℝ :=
  Optimization.qualityProfileArea P solves fVal fInit fRef r₁ r₂ s

theorem areaUnderQualityProfile_def (r₁ r₂ : ℝ) (s : σ) :
    areaUnderQualityProfile P solves fVal fInit fRef r₁ r₂ s =
      Optimization.qualityProfileArea P solves fVal fInit fRef r₁ r₂ s := by
  unfold areaUnderQualityProfile; rfl

/-- Sharp threshold ratio
`τ_M = max_{s ∈ S, p ∈ P} (f_s^{(p)} - f_L^{(p)}) / (f_0^{(p)} - f_L^{(p)})`
over solved pairs `(s, p)`. -/
noncomputable def thresholdRatio (S : Finset σ) : ℝ :=
  Optimization.maxQualityGapRatio S P solves fVal fInit fRef

theorem thresholdRatio_def (S : Finset σ) :
    thresholdRatio P solves fVal fInit fRef S =
      Optimization.maxQualityGapRatio S P solves fVal fInit fRef := by
  unfold thresholdRatio; rfl

/-- Reference choice 1 (`α = 1`): `minSolverObj` bounds every solved objective from below and
agrees with `scaledMinSolverObj` at `α = 1`. -/
theorem minSolverObj_ref_properties (S : Finset σ) {s : σ} {p : ι}
    (hs : s ∈ S) (hsol : solves s p) :
    minSolverObj S solves fVal p ≤ fVal s p ∧
      scaledMinSolverObj S solves fVal 1 p = minSolverObj S solves fVal p := by
  refine ⟨minSolverObj_le S solves fVal hs hsol, ?_⟩
  rw [scaledMinSolverObj_def, one_mul]

/-- Reference choice 1 (`0 < α < 1` when `f* > 0`, or `α > 1` when `f* < 0`): the scaled
reference value `α * f*` lies strictly below `f*`. -/
theorem scaledMinSolverObj_ref_lt_best (S : Finset σ) {α : ℝ} {p : ι}
    (hα : (0 < α ∧ α < 1 ∧ 0 < minSolverObj S solves fVal p) ∨
      (1 < α ∧ minSolverObj S solves fVal p < 0)) :
    scaledMinSolverObj S solves fVal α p < minSolverObj S solves fVal p := by
  rw [scaledMinSolverObj_def]
  rcases hα with ⟨_, hlt, hpos⟩ | ⟨hlt, hneg⟩ <;> nlinarith

/-- Non-strict version of reference choice 1 (`0 < α ≤ 1` when `f* ≥ 0`, or `1 ≤ α` when
`f* ≤ 0`). -/
theorem scaledMinSolverObj_ref_le_best (S : Finset σ) {α : ℝ} {p : ι}
    (hα : (0 < α ∧ α ≤ 1 ∧ 0 ≤ minSolverObj S solves fVal p) ∨
      (1 ≤ α ∧ minSolverObj S solves fVal p ≤ 0)) :
    scaledMinSolverObj S solves fVal α p ≤ minSolverObj S solves fVal p :=
  scaledMinSolverObj_le_minSolverObj S solves fVal hα

/-- Reference choice 3: when at least one solver in `S` solves `p`, the arithmetic mean of
solved objective values lies between the minimum and maximum solved objective values. -/
theorem meanSolverObj_between_min_and_max (S : Finset σ) {p : ι}
    (hex : ∃ s ∈ S, solves s p) :
    minSolverObj S solves fVal p ≤ meanSolverObj S solves fVal p ∧
      meanSolverObj S solves fVal p ≤ maxSolverObj S solves fVal p := by
  classical
  obtain ⟨s₀, hs₀, hsol₀⟩ := hex
  have hne : (S.filter (fun s ↦ solves s p)).Nonempty :=
    ⟨s₀, Finset.mem_filter.2 ⟨hs₀, hsol₀⟩⟩
  have hcard_pos : (0 : ℝ) < ((S.filter (fun s ↦ solves s p)).card : ℝ) :=
    Nat.cast_pos.2 hne.card_pos
  rw [meanSolverObj_def]
  refine ⟨(le_div_iff₀ hcard_pos).2 ?_, (div_le_iff₀ hcard_pos).2 ?_⟩
  · have hsum : ∑ _s ∈ S.filter (fun s ↦ solves s p), minSolverObj S solves fVal p ≤
        ∑ s ∈ S.filter (fun s ↦ solves s p), fVal s p :=
      Finset.sum_le_sum fun s hs ↦
        let ⟨hsS, hsol⟩ := Finset.mem_filter.1 hs
        minSolverObj_le S solves fVal hsS hsol
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum
  · have hsum : ∑ s ∈ S.filter (fun s ↦ solves s p), fVal s p ≤
        ∑ _s ∈ S.filter (fun s ↦ solves s p), maxSolverObj S solves fVal p :=
      Finset.sum_le_sum fun s hs ↦
        let ⟨hsS, hsol⟩ := Finset.mem_filter.1 hs
        le_maxSolverObj S solves fVal hsS hsol
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum

/-- Preliminary property (bullet 3, Section 2): `0 ≤ Q_s(τ) ≤ 1` for all `s` and `τ`. -/
theorem weakQualityProfile_bounds (s : σ) (τ : ℝ) :
    0 ≤ weakQualityProfile P solves fVal fInit fRef s τ ∧
      weakQualityProfile P solves fVal fInit fRef s τ ≤ 1 :=
  ⟨qualityProfile_nonneg P solves fVal fInit fRef s τ,
    qualityProfile_le_one P solves fVal fInit fRef s τ⟩

/-- Preliminary property (bullet 4, Section 2): `Q_s(0)` equals the fraction of benchmark
problems solved by `s` that attain the reference objective value `f_L^{(p)}`. -/
theorem weakQualityProfile_zero_characterization (s : σ)
    [DecidablePred (fun p ↦ solves s p ∧ fVal s p = fRef p)]
    (hlb : ∀ p ∈ P, solves s p → fRef p ≤ fVal s p) :
    weakQualityProfile P solves fVal fInit fRef s 0 =
      ((P.filter (fun p ↦ solves s p ∧ fVal s p = fRef p)).card : ℝ) / (P.card : ℝ) :=
  qualityProfile_zero_eq P solves fVal fInit fRef hlb

/-- Completion at `τ ≥ 1`: when `s` solves every problem in nonempty `P` with descent
`f_s^{(p)}(x^*) ≤ f^{(p)}(x_0^{(p)})` and `f_L^{(p)} ≤ f^{(p)}(x_0^{(p)})`, `Q_s(τ) = 1`. -/
theorem weakQualityProfile_one_eq_one_of_all_solved {s : σ} {τ : ℝ} (hP : P.Nonempty)
    (hsol : ∀ p ∈ P, solves s p) (hgap : ∀ p ∈ P, fRef p ≤ fInit p)
    (hdesc : ∀ p ∈ P, fVal s p ≤ fInit p) (hτ : 1 ≤ τ) :
    weakQualityProfile P solves fVal fInit fRef s τ = 1 :=
  qualityProfile_eq_one_of_one_le P solves fVal fInit fRef hP hsol hgap hdesc hτ

/-- Preliminary property (bullet 5, Section 2): if solver `s` fails on at least one problem in
nonempty `P`, then `Q_s(1) < 1`. -/
theorem weakQualityProfile_one_lt_one_of_failure {s : σ} (hP : P.Nonempty)
    (hgap : ∀ p ∈ P, fRef p ≤ fInit p) (hdesc : ∀ p ∈ P, solves s p → fVal s p ≤ fInit p)
    (hfail : ∃ p ∈ P, ¬ solves s p) :
    weakQualityProfile P solves fVal fInit fRef s 1 < 1 :=
  (qualityProfile_one_lt_one_iff P solves fVal fInit fRef hP hgap hdesc).2 hfail

end DefinitionsAndBasics

/-! ### Lemma 2.2: Affine Invariance -/

section AffineInvariance

variable {σ ι : Type*} (P : Finset ι) (solves : σ → ι → Prop)
  (fVal : σ → ι → ℝ) (fInit fRef : ι → ℝ)

/-- Lemma 2.2 (weak quality profiles): weak quality profiles are invariant under any consistent
affine transformation `y ↦ a * y + b` with `a > 0`. -/
theorem weakQualityProfile_affine_invariant {a b : ℝ} (ha : 0 < a) (s : σ) (τ : ℝ) :
    weakQualityProfile P solves (fun s' p ↦ a * fVal s' p + b)
      (fun p ↦ a * fInit p + b) (fun p ↦ a * fRef p + b) s τ =
      weakQualityProfile P solves fVal fInit fRef s τ :=
  qualityProfile_affine P solves fVal fInit fRef ha s τ

/-- Lemma 2.2 (strong quality profiles): strong quality profiles are invariant under any consistent
affine transformation `y ↦ a * y + b` with `a > 0`. -/
theorem strongQualityProfile_affine_invariant {S : Finset σ} {a b : ℝ} (ha : 0 < a)
    (hex : ∀ p ∈ P, ∃ s ∈ S, solves s p) (s : σ) (τ : ℝ) :
    strongQualityProfile P solves (fun s' p ↦ a * fVal s' p + b)
      (fun p ↦ a * fRef p + b) S s τ =
      strongQualityProfile P solves fVal fRef S s τ :=
  strongQualityProfile_affine P solves fVal fRef ha hex s τ

end AffineInvariance

/-! ### Lemma 2.3: Monotonicity on `[0, 1]` -/

section Monotonicity

variable {σ ι : Type*} (P : Finset ι) (solves : σ → ι → Prop)
  (fVal : σ → ι → ℝ) (fInit fRef : ι → ℝ)

/-- Lemma 2.3 (weak quality profiles): if `f^{(p)}(x_0^{(p)}) ≥ f_L^{(p)}` for all `p ∈ P`,
then `Q_s : [0, 1] → [0, 1]` is nondecreasing for every solver `s`. -/
theorem weakQualityProfile_monotoneOn_unit {s : σ} (hgap : ∀ p ∈ P, fRef p ≤ fInit p) :
    MonotoneOn (weakQualityProfile P solves fVal fInit fRef s) (Set.Icc (0 : ℝ) 1) :=
  (qualityProfile_mono P solves fVal fInit fRef hgap).monotoneOn _

/-- Lemma 2.3 (strong quality profiles): if `max_{t ∈ S} f_t^{(p)}(x^*) ≥ f_L^{(p)}` for all
`p ∈ P`, then the strong quality profile is nondecreasing on `[0, 1]`. -/
theorem strongQualityProfile_monotoneOn_unit {S : Finset σ} {s : σ}
    (hgap : ∀ p ∈ P, fRef p ≤ maxSolverObj S solves fVal p) :
    MonotoneOn (strongQualityProfile P solves fVal fRef S s) (Set.Icc (0 : ℝ) 1) :=
  (strongQualityProfile_mono P solves fVal fRef hgap).monotoneOn _

end Monotonicity

/-! ### Lemma 2.4: Sharp Completion Threshold and Negative-Gap Counterexample -/

section ThresholdAndCounterexample

variable {σ ι : Type*} (P : Finset ι) (solves : σ → ι → Prop)
  (fVal : σ → ι → ℝ) (fInit fRef : ι → ℝ)

/-- Lemma 2.4: when `S` and `P` are nonempty, every solver in `S` solves every problem in `P`,
and `f_L^{(p)} < f^{(p)}(x_0^{(p)})` for all `p ∈ P`, we have `Q_s(τ) = 1` for every `s ∈ S`
and every `τ ≥ τ_M`. -/
theorem weakQualityProfile_eq_one_of_ge_thresholdRatio {S : Finset σ} {τ : ℝ}
    (hS : S.Nonempty) (hP : P.Nonempty) (hsol : ∀ s ∈ S, ∀ p ∈ P, solves s p)
    (hpos : ∀ p ∈ P, fRef p < fInit p)
    (hτ : thresholdRatio P solves fVal fInit fRef S ≤ τ) :
    ∀ s ∈ S, weakQualityProfile P solves fVal fInit fRef s τ = 1 :=
  (forall_qualityProfile_eq_one_iff_maxQualityGapRatio_le S P solves fVal fInit fRef
    hS hP hsol hpos).2 hτ

/-- Lemma 2.4 under the Section 2 choice `f_L^{(p)} = min_{s ∈ S} f_s^{(p)}(x^*)` and Eq. (2.2)
(`f_s^{(p)}(x^*) ≤ f^{(p)}(x_0^{(p)})`): the literal Lemma 2.4 assumption
`f^{(p)}(x_0^{(p)}) ≠ f_L^{(p)}` suffices to deduce `f_L^{(p)} < f^{(p)}(x_0^{(p)})` and hence
`Q_s(τ) = 1` for all `s ∈ S` and `τ ≥ τ_M` (when every solver in `S` solves every problem in
`P`). -/
theorem weakQualityProfile_eq_one_of_ge_thresholdRatio_minSolverObj {S : Finset σ} {τ : ℝ}
    (hS : S.Nonempty) (hP : P.Nonempty) (hsol : ∀ s ∈ S, ∀ p ∈ P, solves s p)
    (hdesc : ∀ s ∈ S, ∀ p ∈ P, fVal s p ≤ fInit p)
    (hne : ∀ p ∈ P, fInit p ≠ minSolverObj S solves fVal p)
    (hτ : thresholdRatio P solves fVal fInit (minSolverObj S solves fVal) S ≤ τ) :
    ∀ s ∈ S, weakQualityProfile P solves fVal fInit (minSolverObj S solves fVal) s τ = 1 := by
  have ⟨s₀, hs₀⟩ := hS
  have hpos : ∀ p ∈ P, minSolverObj S solves fVal p < fInit p := fun p hp ↦
    lt_of_le_of_ne
      (le_trans (minSolverObj_le S solves fVal hs₀ (hsol s₀ hs₀ p hp)) (hdesc s₀ hs₀ p hp))
      (hne p hp).symm
  exact weakQualityProfile_eq_one_of_ge_thresholdRatio P solves fVal fInit
    (minSolverObj S solves fVal) hS hP hsol hpos hτ

/-- Lemma 2.4 with possible solver failures: when `f_L^{(p)} < f^{(p)}(x_0^{(p)})` on `P`,
for every `s ∈ S` and `τ ≥ τ_M`, `Q_s(τ)` equals solver `s`'s success rate `|P_s| / |P|`. -/
theorem weakQualityProfile_eq_successRate_of_ge_thresholdRatio {S : Finset σ} {s : σ} {τ : ℝ}
    [DecidablePred (solves s)] (hs : s ∈ S) (hpos : ∀ p ∈ P, fRef p < fInit p)
    (hτ : thresholdRatio P solves fVal fInit fRef S ≤ τ) :
    weakQualityProfile P solves fVal fInit fRef s τ =
      ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) :=
  qualityProfile_eq_successRate_of_maxQualityGapRatio_le S P solves fVal fInit fRef hs hpos hτ

/-- Counterexample to Lemma 2.4 when `f^{(p)}(x_0^{(p)}) ≠ f_L^{(p)}` is not strengthened to
`f_L^{(p)} < f^{(p)}(x_0^{(p)})`: with `|S| = |P| = 1`, `f^{(0)}(x_0^{(0)}) = 0`,
`f_0^{(0)}(x^*) = 0`, and `f_L^{(0)} = 1`, we have `f_L^{(0)} ≠ f^{(0)}(x_0^{(0)})` and
`f_0^{(0)}(x^*) ≤ f^{(0)}(x_0^{(0)})`, `τ_M = 1`, and `τ = 2 ≥ τ_M`, yet `Q_0(2) = 0 ≠ 1`. -/
theorem counterexample_lem3_negative_gap :
    let S : Finset (Fin 1) := Finset.univ
    let P : Finset (Fin 1) := Finset.univ
    let solves : Fin 1 → Fin 1 → Prop := fun _ _ ↦ True
    let fInit : Fin 1 → ℝ := fun _ ↦ 0
    let fVal : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let fRef : Fin 1 → ℝ := fun _ ↦ 1
    fRef 0 ≠ fInit 0 ∧
    fVal 0 0 ≤ fInit 0 ∧
    thresholdRatio P solves fVal fInit fRef S = 1 ∧
    (1 : ℝ) ≤ 2 ∧
    weakQualityProfile P solves fVal fInit fRef 0 2 = 0 ∧
    weakQualityProfile P solves fVal fInit fRef 0 2 ≠ 1 := by
  classical
  set S : Finset (Fin 1) := Finset.univ
  set P : Finset (Fin 1) := Finset.univ
  set solves : Fin 1 → Fin 1 → Prop := fun _ _ ↦ True
  set fInit : Fin 1 → ℝ := fun _ ↦ 0
  set fVal : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  set fRef : Fin 1 → ℝ := fun _ ↦ 1
  have hne_ref : fRef 0 ≠ fInit 0 := by norm_num [fRef, fInit]
  have hdesc : fVal 0 0 ≤ fInit 0 := by norm_num [fVal, fInit]
  have htauM : thresholdRatio P solves fVal fInit fRef S = 1 := by
    have hne : ((S ×ˢ P).filter (fun sp : Fin 1 × Fin 1 ↦ solves sp.1 sp.2)).Nonempty :=
      ⟨((0, 0) : Fin 1 × Fin 1), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, trivial⟩⟩
    rw [thresholdRatio_def, maxQualityGapRatio_def _ _ _ _ _ _ hne]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hne _ fun sp _ ↦ ?_
      rcases sp with ⟨s, p⟩
      fin_cases s; fin_cases p
      norm_num [fVal, fRef, fInit]
    · have hm : ((0, 0) : Fin 1 × Fin 1) ∈
          (S ×ˢ P).filter (fun sp : Fin 1 × Fin 1 ↦ solves sp.1 sp.2) :=
        Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, trivial⟩
      have hle := Finset.le_sup' (fun sp : Fin 1 × Fin 1 ↦
        (fVal sp.1 sp.2 - fRef sp.2) / (fInit sp.2 - fRef sp.2)) hm
      convert hle using 1
      norm_num [fVal, fRef, fInit]
  have hq : weakQualityProfile P solves fVal fInit fRef 0 2 = 0 := by
    rw [weakQualityProfile_def, qualityProfile_def]
    have hf : P.filter (fun p ↦ solves 0 p ∧
        fVal 0 p - fRef p ≤ 2 * (fInit p - fRef p)) = ∅ := by
      ext p
      fin_cases p
      rw [Finset.mem_filter]
      change (0 : Fin 1) ∈ (Finset.univ : Finset (Fin 1)) ∧
        (True ∧ (0 : ℝ) - 1 ≤ 2 * (0 - 1)) ↔ (0 : Fin 1) ∈ (∅ : Finset (Fin 1))
      simp only [Finset.mem_univ, true_and, Finset.notMem_empty]
      norm_num
    rw [hf]
    simp
  refine ⟨hne_ref, hdesc, htauM, by norm_num, hq, ?_⟩
  rw [hq]
  norm_num

/-- Two-solver (`|S| = 2 ≥ 2`, `|P| = 1 ≥ 1`) external-reference counterexample to Lemma 2.4
when `f^{(p)}(x_0^{(p)}) ≠ f_L^{(p)}` is not strengthened to `f_L^{(p)} < f^{(p)}(x_0^{(p)})`:
with `f^{(0)}(x_0^{(0)}) = 0`, `f_s^{(0)}(x^*) = 0` for `s ∈ Fin 2`, and exogenous `f_L^{(0)} = 1`,
all standing cardinality, non-equality, and Eq. (2.2) assumptions hold, `τ_M = 1`, and
`τ = 2 ≥ τ_M`, yet `Q_s(2) = 0 ≠ 1` for every `s ∈ S`. -/
theorem counterexample_lem3_negative_gap_two_solvers :
    let S : Finset (Fin 2) := Finset.univ
    let P : Finset (Fin 1) := Finset.univ
    let solves : Fin 2 → Fin 1 → Prop := fun _ _ ↦ True
    let fInit : Fin 1 → ℝ := fun _ ↦ 0
    let fVal : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
    let fRef : Fin 1 → ℝ := fun _ ↦ 1
    2 ≤ S.card ∧
    1 ≤ P.card ∧
    fRef 0 ≠ fInit 0 ∧
    (∀ s ∈ S, ∀ p ∈ P, fVal s p ≤ fInit p) ∧
    thresholdRatio P solves fVal fInit fRef S = 1 ∧
    (1 : ℝ) ≤ 2 ∧
    ∀ s ∈ S, weakQualityProfile P solves fVal fInit fRef s 2 = 0 ∧
      weakQualityProfile P solves fVal fInit fRef s 2 ≠ 1 := by
  classical
  set S : Finset (Fin 2) := Finset.univ
  set P : Finset (Fin 1) := Finset.univ
  set solves : Fin 2 → Fin 1 → Prop := fun _ _ ↦ True
  set fInit : Fin 1 → ℝ := fun _ ↦ 0
  set fVal : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
  set fRef : Fin 1 → ℝ := fun _ ↦ 1
  have hS : 2 ≤ S.card := by simp [S]
  have hP : 1 ≤ P.card := by simp [P]
  have hne_ref : fRef 0 ≠ fInit 0 := by norm_num [fRef, fInit]
  have hdesc : ∀ s ∈ S, ∀ p ∈ P, fVal s p ≤ fInit p := fun _ _ _ _ ↦ by norm_num [fVal, fInit]
  have htauM : thresholdRatio P solves fVal fInit fRef S = 1 := by
    have hne : ((S ×ˢ P).filter (fun sp : Fin 2 × Fin 1 ↦ solves sp.1 sp.2)).Nonempty :=
      ⟨((0, 0) : Fin 2 × Fin 1), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, trivial⟩⟩
    rw [thresholdRatio_def, maxQualityGapRatio_def _ _ _ _ _ _ hne]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hne _ fun sp _ ↦ ?_
      rcases sp with ⟨s, p⟩
      fin_cases s <;> fin_cases p <;> norm_num [fVal, fRef, fInit]
    · have hm : ((0, 0) : Fin 2 × Fin 1) ∈
          (S ×ˢ P).filter (fun sp : Fin 2 × Fin 1 ↦ solves sp.1 sp.2) :=
        Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, trivial⟩
      have hle := Finset.le_sup' (fun sp : Fin 2 × Fin 1 ↦
        (fVal sp.1 sp.2 - fRef sp.2) / (fInit sp.2 - fRef sp.2)) hm
      convert hle using 1
      norm_num [fVal, fRef, fInit]
  have hq : ∀ s ∈ S, weakQualityProfile P solves fVal fInit fRef s 2 = 0 := by
    intro s _
    rw [weakQualityProfile_def, qualityProfile_def]
    have hf : P.filter (fun p ↦ solves s p ∧
        fVal s p - fRef p ≤ 2 * (fInit p - fRef p)) = ∅ := by
      ext p
      fin_cases p
      rw [Finset.mem_filter]
      change (0 : Fin 1) ∈ (Finset.univ : Finset (Fin 1)) ∧
        (True ∧ (0 : ℝ) - 1 ≤ 2 * (0 - 1)) ↔ (0 : Fin 1) ∈ (∅ : Finset (Fin 1))
      simp only [Finset.mem_univ, true_and, Finset.notMem_empty]
      norm_num
    rw [hf]
    simp
  refine ⟨hS, hP, hne_ref, hdesc, htauM, by norm_num, fun s hs ↦ ⟨hq s hs, ?_⟩⟩
  rw [hq s hs]
  norm_num

end ThresholdAndCounterexample

/-! ### Observation 2.5 & Lemma 2.6: Power Scaling and Ranking Invariance -/

section ScalingAndRanking

variable {σ ι : Type*} (P : Finset ι) (solves : σ → ι → Prop)
  (fVal : σ → ι → ℝ) (fInit fRef : ι → ℝ)

/-- Observation 2.5 (abscissa exponent `r₁`): for `τ ∈ (0, 1]` and `r₂ ≥ 0`, increasing `r₁`
compresses `τ^{r₁}` and decreases `[Q_s(τ^{r₁})]^{r₂}`. -/
theorem scaledQualityProfile_r1_compression_expansion {s : σ} {τ r₁ r₁' r₂ : ℝ}
    (hgap : ∀ p ∈ P, fRef p ≤ fInit p) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hr₁ : r₁ ≤ r₁') (hr₂ : 0 ≤ r₂) :
    scaledQualityProfilePaper P solves fVal fInit fRef r₁' r₂ s τ ≤
      scaledQualityProfilePaper P solves fVal fInit fRef r₁ r₂ s τ := by
  rw [scaledQualityProfilePaper_def, scaledQualityProfilePaper_def,
    scaledQualityProfile_def, scaledQualityProfile_def]
  exact Real.rpow_le_rpow (qualityProfile_nonneg P solves fVal fInit fRef s _)
    (qualityProfile_rpow_anti_exponent P solves fVal fInit fRef hgap hτ0 hτ1 hr₁) hr₂

/-- Observation 2.5 (ordinate exponent `r₂`): increasing `r₂ ≥ 0` decreases
`[Q_s(τ^{r₁})]^{r₂}`. -/
theorem scaledQualityProfile_r2_compression_expansion {r₁ r₂ r₂' : ℝ}
    (hr₂ : 0 ≤ r₂) (hr : r₂ ≤ r₂') (s : σ) (τ : ℝ) :
    scaledQualityProfilePaper P solves fVal fInit fRef r₁ r₂' s τ ≤
      scaledQualityProfilePaper P solves fVal fInit fRef r₁ r₂ s τ :=
  scaledQualityProfile_anti_r2 P solves fVal fInit fRef hr₂ hr s τ

/-- Observation 2.5 midpoint abscissa scaling example: `(1 / 2)^5 = 1 / 32`. -/
theorem midpoint_abscissa_scaling_r1_five : (1 / 2 : ℝ) ^ (5 : ℝ) = 1 / 32 := by
  norm_num

/-- Observation 2.5 midpoint ordinate scaling example: `(1 / 2)^6 = 1 / 64`. -/
theorem midpoint_ordinate_scaling_r2_six : (1 / 2 : ℝ) ^ (6 : ℝ) = 1 / 64 := by
  norm_num

/-- Lemma 2.6 (pairwise subinterval ranking invariance): for any `r₁, r₂ > 0` and
`0 ≤ τ_l, τ_u`, the relative order of `Q_s` and `Q_t` on `[τ_l, τ_u]` coincides with the order
of `[Q_s(τ^{r₁})]^{r₂}` and `[Q_t(τ^{r₁})]^{r₂}` on `[τ_l^{1/r₁}, τ_u^{1/r₁}]`. -/
theorem scaledQualityProfile_subinterval_ranking_invariant {r₁ r₂ τ_l τ_u : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h0 : 0 ≤ τ_l) (hu : 0 ≤ τ_u) (s t : σ) :
    (∀ τ ∈ Set.Icc (τ_l ^ (1 / r₁)) (τ_u ^ (1 / r₁)),
      scaledQualityProfilePaper P solves fVal fInit fRef r₁ r₂ s τ ≤
        scaledQualityProfilePaper P solves fVal fInit fRef r₁ r₂ t τ) ↔
      (∀ u ∈ Set.Icc τ_l τ_u,
        weakQualityProfile P solves fVal fInit fRef s u ≤
          weakQualityProfile P solves fVal fInit fRef t u) :=
  scaledQualityProfile_le_on_rpow_Icc_iff P solves fVal fInit fRef hr₁ hr₂ h0 hu s t

/-- Lemma 2.6 (finite solver-set subinterval ranking invariance): across any finite solver set
`S : Finset σ`, all pairwise subinterval rankings are simultaneously preserved under `(r₁, r₂)`. -/
theorem scaledQualityProfile_finset_subinterval_ranking_invariant (S : Finset σ)
    {r₁ r₂ τ_l τ_u : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h0 : 0 ≤ τ_l) (hu : 0 ≤ τ_u) :
    ∀ s ∈ S, ∀ t ∈ S,
      ((∀ τ ∈ Set.Icc (τ_l ^ (1 / r₁)) (τ_u ^ (1 / r₁)),
        scaledQualityProfilePaper P solves fVal fInit fRef r₁ r₂ s τ ≤
          scaledQualityProfilePaper P solves fVal fInit fRef r₁ r₂ t τ) ↔
        (∀ u ∈ Set.Icc τ_l τ_u,
          weakQualityProfile P solves fVal fInit fRef s u ≤
            weakQualityProfile P solves fVal fInit fRef t u)) :=
  fun s _ t _ ↦ scaledQualityProfile_subinterval_ranking_invariant
    P solves fVal fInit fRef hr₁ hr₂ h0 hu s t

/-- Lemma 2.6 (pairwise global ranking invariance on `[0, 1]`): for any `r₁, r₂ > 0`, the
relative ranking between `Q_s` and `Q_t` on `[0, 1]` is invariant under `(r₁, r₂)`. -/
theorem scaledQualityProfile_unit_ranking_invariant {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (s t : σ) :
    (∀ τ ∈ Set.Icc (0 : ℝ) 1,
      scaledQualityProfilePaper P solves fVal fInit fRef r₁ r₂ s τ ≤
        scaledQualityProfilePaper P solves fVal fInit fRef r₁ r₂ t τ) ↔
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        weakQualityProfile P solves fVal fInit fRef s u ≤
          weakQualityProfile P solves fVal fInit fRef t u) :=
  scaledQualityProfile_le_on_unit_iff P solves fVal fInit fRef hr₁ hr₂ s t

/-- Lemma 2.6 (finite solver-set global ranking invariance on `[0, 1]`): across any finite
solver set `S : Finset σ`, all pairwise rankings on `[0, 1]` are invariant under `(r₁, r₂)`. -/
theorem scaledQualityProfile_finset_unit_ranking_invariant (S : Finset σ)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∀ s ∈ S, ∀ t ∈ S,
      ((∀ τ ∈ Set.Icc (0 : ℝ) 1,
        scaledQualityProfilePaper P solves fVal fInit fRef r₁ r₂ s τ ≤
          scaledQualityProfilePaper P solves fVal fInit fRef r₁ r₂ t τ) ↔
        (∀ u ∈ Set.Icc (0 : ℝ) 1,
          weakQualityProfile P solves fVal fInit fRef s u ≤
            weakQualityProfile P solves fVal fInit fRef t u)) :=
  fun s _ t _ ↦ scaledQualityProfile_unit_ranking_invariant
    P solves fVal fInit fRef hr₁ hr₂ s t

end ScalingAndRanking

/-! ### Section 2.1: Relative and Absolute Accuracy via Base-10 Logarithms -/

section RelativeAndAbsoluteAccuracy

/-- Section 2.1 base-10 logarithmic accuracy bound: when `fRef < fVal ≤ fInit`, `0 < τ ≤ 1`,
`0 ≤ r₁`, and `fVal - fRef ≤ τ ^ r₁ * (fInit - fRef)`, the logarithmic accuracy gain satisfies
`0 ≤ -(r₁ * log₁₀ τ) ≤ -log₁₀((fVal - fRef) / (fInit - fRef))` (strict `fRef < fVal` guards
`Real.logb 10` away from `0`). -/
theorem relative_absolute_log10_accuracy_bound {fVal fInit fRef τ r₁ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hr₁ : 0 ≤ r₁)
    (hstrict : fRef < fVal) (hle_init : fVal ≤ fInit)
    (hle : fVal - fRef ≤ τ ^ r₁ * (fInit - fRef)) :
    0 ≤ -(r₁ * Real.logb 10 τ) ∧
      -(r₁ * Real.logb 10 τ) ≤ -Real.logb 10 ((fVal - fRef) / (fInit - fRef)) := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  have hlog_nonpos : Real.logb 10 τ ≤ 0 := by
    have := Real.logb_le_logb_of_le h10 hτ0 hτ1
    rwa [Real.logb_one] at this
  have hleft : 0 ≤ -(r₁ * Real.logb 10 τ) := by
    nlinarith
  exact ⟨hleft, log10_gap_ratio_le hτ0 (lt_of_lt_of_le hstrict hle_init) hstrict hle⟩

/-- Section 2.1 exact-digit corollary (`τ = 1 / 10`, `r₁ = k : ℕ`): satisfying the scaled
tolerance at `τ = 0.1` and exponent `k` with `fRef < fVal ≤ fInit` guarantees at least `k`
base-10 digits of relative gap reduction `-log₁₀((fVal - fRef) / (fInit - fRef)) ≥ k`. -/
theorem log10_accuracy_digits_bound {fVal fInit fRef : ℝ} {k : ℕ}
    (hstrict : fRef < fVal) (hle_init : fVal ≤ fInit)
    (hle : fVal - fRef ≤ (1 / 10 : ℝ) ^ (k : ℝ) * (fInit - fRef)) :
    (k : ℝ) ≤ -Real.logb 10 ((fVal - fRef) / (fInit - fRef)) := by
  have h := (relative_absolute_log10_accuracy_bound (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (1 / 10 : ℝ) ≤ 1) (Nat.cast_nonneg k) hstrict hle_init hle).2
  have hlog10 : Real.logb 10 (1 / 10 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)]
  rw [hlog10] at h
  linarith

end RelativeAndAbsoluteAccuracy

/-! ### Lemma 2.7: Solver-Set Independence vs. Reference-Set Dependence -/

section SolverSetRobustness

variable {σ ι : Type*} (P : Finset ι) (solves : σ → ι → Prop)
  (fVal : σ → ι → ℝ) (fInit : ι → ℝ)

/-- Lemma 2.7 (part 1): when the reference values `f_L^{(p)}` are determined independently of
the solver set `S`, each solver's quality profile `Q_s(τ)` is unaffected by adding or removing
other solvers in `S`. -/
theorem weakQualityProfile_solver_set_independent {fRef₁ fRef₂ : ι → ℝ}
    (href : ∀ p ∈ P, fRef₁ p = fRef₂ p) (s : σ) (τ : ℝ) :
    weakQualityProfile P solves fVal fInit fRef₁ s τ =
      weakQualityProfile P solves fVal fInit fRef₂ s τ :=
  qualityProfile_eq_of_fRef_eq P solves fVal fInit fRef₁ href s τ

/-- Lemma 2.7 (part 2): when `f_L^{(p)} = min_{s ∈ S} f_s^{(p)}(x^*)`, enlarging the solver
set `S₁ ⊆ S₂` can strictly decrease `Q_t(τ)` for an existing solver `t ∈ S₁`. -/
theorem weakQualityProfile_depends_on_reference_solvers :
    let S₁ : Finset (Fin 2) := {0}
    let S₂ : Finset (Fin 2) := Finset.univ
    let P : Finset (Fin 1) := Finset.univ
    let solves : Fin 2 → Fin 1 → Prop := fun _ _ ↦ True
    let fInit : Fin 1 → ℝ := fun _ ↦ 10
    let fVal : Fin 2 → Fin 1 → ℝ := fun s _ ↦ if s = 0 then 5 else 0
    let fRef₁ := minSolverObj S₁ solves fVal
    let fRef₂ := minSolverObj S₂ solves fVal
    S₁ ⊆ S₂ ∧ (0 : Fin 2) ∈ S₁ ∧
      weakQualityProfile P solves fVal fInit fRef₂ 0 (1 / 4) <
        weakQualityProfile P solves fVal fInit fRef₁ 0 (1 / 4) := by
  classical
  set S₁ : Finset (Fin 2) := {0}
  set S₂ : Finset (Fin 2) := Finset.univ
  set P : Finset (Fin 1) := Finset.univ
  set solves : Fin 2 → Fin 1 → Prop := fun _ _ ↦ True
  set fInit : Fin 1 → ℝ := fun _ ↦ 10
  set fVal : Fin 2 → Fin 1 → ℝ := fun s _ ↦ if s = 0 then 5 else 0
  have href₁ : minSolverObj S₁ solves fVal 0 = 5 := by
    refine le_antisymm ?_ (le_minSolverObj S₁ solves fVal
      ⟨0, Finset.mem_singleton_self _, trivial⟩ fun s hs _ ↦ ?_)
    · simpa [fVal] using minSolverObj_le S₁ solves fVal
        (Finset.mem_singleton_self (0 : Fin 2)) (s := 0) (p := 0) trivial
    · rw [Finset.mem_singleton] at hs
      subst hs
      norm_num [fVal]
  have href₂ : minSolverObj S₂ solves fVal 0 = 0 := by
    refine le_antisymm ?_ (le_minSolverObj S₂ solves fVal
      ⟨1, Finset.mem_univ _, trivial⟩ fun s _ _ ↦ ?_)
    · simpa [fVal] using minSolverObj_le S₂ solves fVal
        (Finset.mem_univ (1 : Fin 2)) (s := 1) (p := 0) trivial
    · fin_cases s <;> norm_num [fVal]
  have hq₁ :
      weakQualityProfile P solves fVal fInit (minSolverObj S₁ solves fVal) 0 (1 / 4) = 1 := by
    rw [weakQualityProfile_def, qualityProfile_def]
    have hf : P.filter (fun p ↦ solves 0 p ∧
        fVal 0 p - minSolverObj S₁ solves fVal p ≤
          (1 / 4) * (fInit p - minSolverObj S₁ solves fVal p)) = P := by
      ext p
      fin_cases p
      rw [Finset.mem_filter]
      change (0 : Fin 1) ∈ (Finset.univ : Finset (Fin 1)) ∧
        (True ∧ (5 : ℝ) - minSolverObj S₁ solves fVal 0 ≤
          (1 / 4) * (10 - minSolverObj S₁ solves fVal 0)) ↔
        (0 : Fin 1) ∈ (Finset.univ : Finset (Fin 1))
      simp only [Finset.mem_univ, true_and, iff_true, href₁]
      norm_num
    rw [hf]
    simp [P]
  have hq₂ :
      weakQualityProfile P solves fVal fInit (minSolverObj S₂ solves fVal) 0 (1 / 4) = 0 := by
    rw [weakQualityProfile_def, qualityProfile_def]
    have hf : P.filter (fun p ↦ solves 0 p ∧
        fVal 0 p - minSolverObj S₂ solves fVal p ≤
          (1 / 4) * (fInit p - minSolverObj S₂ solves fVal p)) = ∅ := by
      ext p
      fin_cases p
      rw [Finset.mem_filter]
      change (0 : Fin 1) ∈ (Finset.univ : Finset (Fin 1)) ∧
        (True ∧ (5 : ℝ) - minSolverObj S₂ solves fVal 0 ≤
          (1 / 4) * (10 - minSolverObj S₂ solves fVal 0)) ↔
        (0 : Fin 1) ∈ (∅ : Finset (Fin 1))
      simp only [Finset.mem_univ, true_and, Finset.notMem_empty, href₂]
      norm_num
    rw [hf]
    simp
  refine ⟨Finset.subset_univ S₁, Finset.mem_singleton_self 0, ?_⟩
  rw [hq₁, hq₂]
  norm_num

end SolverSetRobustness

/-! ### Observations 2.8–2.10: Data Profiles, Area, Reparametrization, and Eq. (2.5) -/

section ObservationsAndArea

variable {σ ι : Type*} (P : Finset ι) (solves : σ → ι → Prop)
  (fVal : σ → ι → ℝ) (fInit fRef : ι → ℝ)

/-- Observation 2.8 (Section 2.1): at `τ = 0.1 ^ q`, `Q_s(0.1 ^ q)` coincides with the
asymptotic fraction of benchmark problems solved within precision `0.1 ^ q` in a Moré–Wild
data profile. -/
theorem qualityProfile_dataProfile_precision_match (s : σ) (q : ℝ)
    [DecidablePred (fun p ↦ solves s p ∧
      fVal s p - fRef p ≤ (0.1 : ℝ) ^ q * (fInit p - fRef p))] :
    weakQualityProfile P solves fVal fInit fRef s ((0.1 : ℝ) ^ q) =
      ((P.filter (fun p ↦ solves s p ∧
        fVal s p - fRef p ≤ (0.1 : ℝ) ^ q * (fInit p - fRef p))).card : ℝ) /
        (P.card : ℝ) := by
  rw [weakQualityProfile_def, qualityProfile_def]

/-- Observation 2.9: the area under `[Q_s(τ^{r₁})]^{r₂}` on `[0, 1]` lies in `[0, 1]` whenever
`r₁, r₂ ≥ 0` and `f_L^{(p)} ≤ f^{(p)}(x_0^{(p)})` for all `p ∈ P`. -/
theorem areaUnderQualityProfile_bounds {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hgap : ∀ p ∈ P, fRef p ≤ fInit p) (s : σ) :
    0 ≤ areaUnderQualityProfile P solves fVal fInit fRef r₁ r₂ s ∧
      areaUnderQualityProfile P solves fVal fInit fRef r₁ r₂ s ≤ 1 :=
  ⟨qualityProfileArea_nonneg P solves fVal fInit fRef r₁ r₂ s,
    qualityProfileArea_le_one P solves fVal fInit fRef hr₁ hr₂ hgap s⟩

/-- Observation 2.9 (monotonicity in profile dominance): if solver `t` dominates solver `s`
pointwise on `[0, 1]`, then `areaUnderQualityProfile ... s ≤ areaUnderQualityProfile ... t`. -/
theorem areaUnderQualityProfile_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hgap : ∀ p ∈ P, fRef p ≤ fInit p) {s t : σ}
    (hle : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      scaledQualityProfilePaper P solves fVal fInit fRef r₁ r₂ s τ ≤
        scaledQualityProfilePaper P solves fVal fInit fRef r₁ r₂ t τ) :
    areaUnderQualityProfile P solves fVal fInit fRef r₁ r₂ s ≤
      areaUnderQualityProfile P solves fVal fInit fRef r₁ r₂ t :=
  qualityProfileArea_mono P solves fVal fInit fRef hr₁ hr₂ hgap hle

/-- Observation 2.9 (`r₁ = r₂ = 1` closed form): when `s` solves every `p ∈ P` with
`f_L^{(p)} ≤ f_s^{(p)}(x^*) ≤ f^{(p)}(x_0^{(p)})` and `f_L^{(p)} < f^{(p)}(x_0^{(p)})`, the area
under `Q_s` equals
`1 - (1 / |P|) ∑_{p ∈ P} (f_s^{(p)}(x^*) - f_L^{(p)}) / (f^{(p)}(x_0^{(p)}) - f_L^{(p)})`. -/
theorem areaUnderQualityProfile_one_one_closed_form {s : σ} (hP : P.Nonempty)
    (hsol : ∀ p ∈ P, solves s p) (hpos : ∀ p ∈ P, fRef p < fInit p)
    (hlb : ∀ p ∈ P, fRef p ≤ fVal s p) (hub : ∀ p ∈ P, fVal s p ≤ fInit p) :
    areaUnderQualityProfile P solves fVal fInit fRef 1 1 s =
      1 - (∑ p ∈ P, (fVal s p - fRef p) / (fInit p - fRef p)) / (P.card : ℝ) :=
  qualityProfileArea_one_one_eq P solves fVal fInit fRef hP hsol hpos hlb hub

/-- Observation 2.10: for strictly increasing reparametrizations `φ₁, φ₂ : ℝ → ℝ` fixing `0`
and `1`, `φ₂(Q_s(φ₁(τ)))` takes values in `[0, 1]` for `τ ∈ [0, 1]`, is nondecreasing on
`[0, 1]` when `fRef ≤ fInit`, satisfies `φ₂(Q_s(φ₁(0))) = φ₂(Q_s(0))` and
`φ₂(Q_s(φ₁(1))) = φ₂(Q_s(1))` (mapping `0 ↦ 0` and `1 ↦ 1`), and preserves pointwise solver
ranking. -/
theorem reparamQualityProfile_unit_bijection_properties {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁_mono : StrictMono φ₁) (hφ₁_zero : φ₁ 0 = 0) (hφ₁_one : φ₁ 1 = 1)
    (hφ₂_mono : StrictMono φ₂) (hφ₂_zero : φ₂ 0 = 0) (hφ₂_one : φ₂ 1 = 1)
    (hgap : ∀ p ∈ P, fRef p ≤ fInit p) (s t : σ) :
    (∀ τ ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ ∧
        reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ ≤ 1) ∧
    MonotoneOn (reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s)
      (Set.Icc (0 : ℝ) 1) ∧
    (reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s 0 =
      φ₂ (weakQualityProfile P solves fVal fInit fRef s 0)) ∧
    (reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s 1 =
      φ₂ (weakQualityProfile P solves fVal fInit fRef s 1)) ∧
    (weakQualityProfile P solves fVal fInit fRef s 0 = 0 →
      reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s 0 = 0) ∧
    (weakQualityProfile P solves fVal fInit fRef s 1 = 1 →
      reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s 1 = 1) ∧
    (∀ τ : ℝ,
      reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ ≤
        reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ t τ ↔
        weakQualityProfile P solves fVal fInit fRef s (φ₁ τ) ≤
          weakQualityProfile P solves fVal fInit fRef t (φ₁ τ)) := by
  refine ⟨fun τ _ ↦ ?_, fun τ₁ _ τ₂ _ hle ↦ ?_, ?_, ?_, fun h0 ↦ ?_, fun h1 ↦ ?_, fun τ ↦ ?_⟩
  · rw [reparamQualityProfilePaper_def, reparamQualityProfile_def]
    refine ⟨?_, ?_⟩
    · rw [← hφ₂_zero]
      exact hφ₂_mono.monotone (qualityProfile_nonneg P solves fVal fInit fRef s (φ₁ τ))
    · rw [← hφ₂_one]
      exact hφ₂_mono.monotone (qualityProfile_le_one P solves fVal fInit fRef s (φ₁ τ))
  · rw [reparamQualityProfilePaper_def, reparamQualityProfilePaper_def,
      reparamQualityProfile_def, reparamQualityProfile_def]
    exact hφ₂_mono.monotone
      (qualityProfile_mono P solves fVal fInit fRef hgap (hφ₁_mono.monotone hle))
  · rw [reparamQualityProfilePaper_def, reparamQualityProfile_def, hφ₁_zero,
      weakQualityProfile_def]
  · rw [reparamQualityProfilePaper_def, reparamQualityProfile_def, hφ₁_one,
      weakQualityProfile_def]
  · rw [reparamQualityProfilePaper_def, reparamQualityProfile_def, hφ₁_zero]
    rw [weakQualityProfile_def] at h0
    rw [h0, hφ₂_zero]
  · rw [reparamQualityProfilePaper_def, reparamQualityProfile_def, hφ₁_one]
    rw [weakQualityProfile_def] at h1
    rw [h1, hφ₂_one]
  · exact reparamQualityProfile_le_iff P solves fVal fInit fRef hφ₂_mono s t τ

/-- Pairwise squared separation integral in Eq. (2.5):
`∫_0^1 ∑_{s ∈ S} ∑_{t ∈ S \ {s}} (φ₂(Q_s(φ₁(τ))) - φ₂(Q_t(φ₁(τ))))^2 dτ`. -/
noncomputable def pairwiseSeparationIntegral [DecidableEq σ] (S : Finset σ)
    (φ₁ φ₂ : ℝ → ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(1 : ℝ),
    ∑ s ∈ S, ∑ t ∈ S.erase s,
      (reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ -
        reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ t τ) ^ 2

theorem pairwiseSeparationIntegral_def [DecidableEq σ] (S : Finset σ)
    (φ₁ φ₂ : ℝ → ℝ) :
    pairwiseSeparationIntegral P solves fVal fInit fRef S φ₁ φ₂ =
      ∫ τ in (0 : ℝ)..(1 : ℝ),
        ∑ s ∈ S, ∑ t ∈ S.erase s,
          (reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ -
            reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ t τ) ^ 2 := by
  unfold pairwiseSeparationIntegral; rfl

/-- Nonnegativity of the Eq. (2.5) pairwise separation integral. -/
theorem pairwiseSeparationIntegral_nonneg [DecidableEq σ] (S : Finset σ)
    (φ₁ φ₂ : ℝ → ℝ) :
    0 ≤ pairwiseSeparationIntegral P solves fVal fInit fRef S φ₁ φ₂ := by
  rw [pairwiseSeparationIntegral_def]
  refine intervalIntegral.integral_nonneg zero_le_one fun τ _ ↦ ?_
  exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ sq_nonneg _

/-- Symmetry of the ordered-pair summation inside the Eq. (2.5) separation integral. -/
theorem pairwiseSeparationIntegral_sum_symm [DecidableEq σ] (S : Finset σ)
    (φ₁ φ₂ : ℝ → ℝ) (τ : ℝ) :
    (∑ s ∈ S, ∑ t ∈ S.erase s,
      (reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ -
        reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ t τ) ^ 2) =
      ∑ s ∈ S, ∑ t ∈ S.erase s,
        (reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ t τ -
          reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ) ^ 2 := by
  have h1 : ∀ s ∈ S,
      (∑ t ∈ S.erase s,
        (reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ -
          reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ t τ) ^ 2) =
      (∑ t ∈ S,
        (reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ -
          reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ t τ) ^ 2) -
        (reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ -
          reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ) ^ 2 :=
    fun _ hs ↦ Finset.sum_erase_eq_sub hs
  have h2 : ∀ s ∈ S,
      (∑ t ∈ S.erase s,
        (reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ t τ -
          reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ) ^ 2) =
      (∑ t ∈ S,
        (reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ t τ -
          reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ) ^ 2) -
        (reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ -
          reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ) ^ 2 :=
    fun _ hs ↦ Finset.sum_erase_eq_sub hs
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]

/-- Vanishing of the Eq. (2.5) separation integral when all solvers in `S` have identical
quality profiles along `φ₁([0, 1])`. -/
theorem pairwiseSeparationIntegral_eq_zero_of_eq [DecidableEq σ] (S : Finset σ)
    (φ₁ φ₂ : ℝ → ℝ)
    (heq : ∀ s ∈ S, ∀ t ∈ S, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      weakQualityProfile P solves fVal fInit fRef s (φ₁ τ) =
        weakQualityProfile P solves fVal fInit fRef t (φ₁ τ)) :
    pairwiseSeparationIntegral P solves fVal fInit fRef S φ₁ φ₂ = 0 := by
  rw [pairwiseSeparationIntegral_def]
  have hzero : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      (∑ s ∈ S, ∑ t ∈ S.erase s,
        (reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ s τ -
          reparamQualityProfilePaper P solves fVal fInit fRef φ₁ φ₂ t τ) ^ 2) = 0 := by
    intro τ hτ
    rw [Set.uIcc_of_le zero_le_one] at hτ
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t ht ↦ ?_
    have hq : weakQualityProfile P solves fVal fInit fRef s (φ₁ τ) =
        weakQualityProfile P solves fVal fInit fRef t (φ₁ τ) :=
      heq s hs t (Finset.mem_of_mem_erase ht) τ hτ
    simp only [reparamQualityProfilePaper_def, reparamQualityProfile_def,
      ← weakQualityProfile_def] at *
    rw [hq, sub_self, sq, zero_mul]
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

end ObservationsAndArea

end Papers.arxiv_2607_16798

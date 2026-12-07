module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawon Pratiher, "A Simple Trigonometric
   Classification of Quintic Roots", arXiv:2603.28352v1, https://arxiv.org/abs/2603.28352v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2603_28352.ExteriorAndCritical

import all Papers.arxiv_2603_28352.ExteriorAndCritical
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Trigonometric Classification of Real Quintic Roots

Formalizes Section 1 (real-root count parity $\{1, 3, 5\}$) and Section 4 (Theorems `thm:five`,
`thm:three`, `thm:one`, and the Section 4.1 decision procedure) of Sawon Pratiher, *"A Simple
Trigonometric Classification of Quintic Roots"* (`arXiv:2603.28352`): decomposition of the real
root count $N_{\mathrm{real}} = N_{\mathrm{int}} + N_{\mathrm{ext}}$, complex-conjugate pairing
of non-real roots giving $N_{\mathrm{real}} \in \{1, 3, 5\}$ and existence of at least one real
root, exact and generic classification theorems for five, three, and one real roots, and the
six-step trigonometric decision procedure.

## Main declarations

* `Papers.«arxiv-2603.28352».realRootCount`,
  `Papers.«arxiv-2603.28352».interiorRootCount`,
  `Papers.«arxiv-2603.28352».nonRealComplexRootCount`: real root count $N_{\mathrm{real}}$ on
  $\mathbb{R}$, interior real root count $N_{\mathrm{int}}$ on $[-u, u]$, and non-real complex
  root count on $\mathbb{C} \setminus \mathbb{R}$, all counted with multiplicity.
* `Papers.«arxiv-2603.28352».realRootCount_depressedQuintic_eq_interior_add_exterior`:
  decomposition $N_{\mathrm{real}} = N_{\mathrm{int}} + N_{\mathrm{ext}}$ for $m < 0$.
* `Papers.«arxiv-2603.28352».five_eq_realRootCount_add_nonRealComplexRootCount`,
  `Papers.«arxiv-2603.28352».even_nonRealComplexRootCount`,
  `Papers.«arxiv-2603.28352».realRootCount_depressedQuintic_mem_one_three_five`,
  `Papers.«arxiv-2603.28352».exists_real_root_depressedQuintic`: fundamental theorem of algebra
  and complex-conjugate pairing yielding $N_{\mathrm{real}} \in \{1, 3, 5\}$ and at least one real
  root.
* `Papers.«arxiv-2603.28352».ncard_zeroSet_quinticTrigF_le_interiorRootCount`,
  `Papers.«arxiv-2603.28352».interiorRootCount_eq_ncard_zeroSet_of_nodup`: comparison between
  distinct trigonometric zeros of $f$ on $[0, \pi]$ and the interior root count
  $N_{\mathrm{int}}$.
* `Papers.«arxiv-2603.28352».five_real_roots_iff`,
  `Papers.«arxiv-2603.28352».five_real_roots_iff_splits`,
  `Papers.«arxiv-2603.28352».five_real_roots_in_Icc_of_five_zeros`: characterization of five real
  roots and sufficient condition for all five roots $t_k = u \cos \theta_k$ to lie in $[-u, u]$.
* `Papers.«arxiv-2603.28352».three_real_roots_iff`,
  `Papers.«arxiv-2603.28352».three_real_roots_scenario_a`,
  `Papers.«arxiv-2603.28352».three_real_roots_scenario_a_converse`,
  `Papers.«arxiv-2603.28352».three_real_roots_scenario_b`,
  `Papers.«arxiv-2603.28352».three_real_roots_scenario_c`: characterization and three scenarios
  $(N_{\mathrm{int}}, N_{\mathrm{ext}}) \in \{(3, 0), (1, 2), (2, 1)\}$ for three real roots.
* `Papers.«arxiv-2603.28352».one_real_root_iff`,
  `Papers.«arxiv-2603.28352».one_real_root_scenario_a`,
  `Papers.«arxiv-2603.28352».one_real_root_scenario_b`,
  `Papers.«arxiv-2603.28352».one_real_root_scenario_c`: characterization and three scenarios for a
  unique real root.
* `Papers.«arxiv-2603.28352».classifyQuinticRoots_generic`: combined generic decision formula
  $N_{\mathrm{real}} = \#\{\theta \in [0, \pi] \mid f(\theta) = 0\} + \mathbf{1}_{f(0) < 0} +
  \mathbf{1}_{f(\pi) > 0} \in \{1, 3, 5\}$.

## Source correspondence

`arXiv:2603.28352`:

* Section 1: `realRootCount`, `nonRealComplexRootCount`,
  `five_eq_realRootCount_add_nonRealComplexRootCount`, `even_nonRealComplexRootCount`,
  `realRootCount_depressedQuintic_mem_one_three_five`, `one_le_realRootCount_depressedQuintic`,
  `exists_real_root_depressedQuintic`.
* Section 4 (`\label{eq:Nreal}`): `interiorRootCount`,
  `realRootCount_depressedQuintic_eq_interior_add_exterior`,
  `ncard_zeroSet_quinticTrigF_le_interiorRootCount`,
  `interiorRootCount_eq_ncard_zeroSet_of_nodup`.
* Section 4 (`\label{thm:five}`): `five_real_roots_iff`, `five_real_roots_iff_splits`,
  `five_real_roots_in_Icc_of_five_zeros`.
* Section 4 (`\label{thm:three}`): `three_real_roots_iff`,
  `nonRealComplexRootCount_eq_two_of_realRootCount_eq_three`, `three_real_roots_scenario_a`,
  `three_real_roots_scenario_a_converse`, `three_real_roots_scenario_b`,
  `three_real_roots_scenario_c`.
* Section 4 (`\label{thm:one}`): `one_real_root_iff`,
  `nonRealComplexRootCount_eq_four_of_realRootCount_eq_one`, `one_real_root_scenario_a`,
  `one_real_root_scenario_b`, `one_real_root_scenario_c`.
* Section 4.1: `classifyQuinticRoots_generic`.
-/

public section

namespace Papers.arxiv_2603_28352

open Polynomial

/-! ### Section 1 & Equation `eq:Nreal`: Root Counts, Decomposition, and Parity -/

/-- Total number of real roots (counted with multiplicity) of a real polynomial $P$. -/
noncomputable def realRootCount (P : ℝ[X]) : ℕ := P.roots.card

theorem realRootCount_def (P : ℝ[X]) : realRootCount P = P.roots.card := by simp [realRootCount]

/-- Number of interior real roots (counted with multiplicity) of `depressedQuintic m n p q` in
$[-u, u]$. -/
noncomputable def interiorRootCount (m n p q : ℝ) : ℕ :=
  ((depressedQuintic m n p q).roots.filter (fun t ↦ -scaleU m ≤ t ∧ t ≤ scaleU m)).card

theorem interiorRootCount_def (m n p q : ℝ) :
    interiorRootCount m n p q =
      ((depressedQuintic m n p q).roots.filter (fun t ↦ -scaleU m ≤ t ∧ t ≤ scaleU m)).card := by
  simp [interiorRootCount]

/-- Number of non-real complex roots (counted with multiplicity) of a real polynomial $P$. -/
noncomputable def nonRealComplexRootCount (P : ℝ[X]) : ℕ :=
  ((P.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.im ≠ 0)).card

theorem nonRealComplexRootCount_def (P : ℝ[X]) :
    nonRealComplexRootCount P =
      ((P.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.im ≠ 0)).card := by
  simp [nonRealComplexRootCount]

private lemma exteriorPosRootCount_eq (m n p q : ℝ) :
    exteriorPosRootCount m n p q =
      ((depressedQuintic m n p q).roots.filter (fun t ↦ scaleU m < t)).card := rfl

private lemma exteriorNegRootCount_eq (m n p q : ℝ) :
    exteriorNegRootCount m n p q =
      ((depressedQuintic m n p q).roots.filter (fun t ↦ t < -scaleU m)).card := rfl

private lemma exteriorRootCount_eq (m n p q : ℝ) :
    exteriorRootCount m n p q =
      exteriorPosRootCount m n p q + exteriorNegRootCount m n p q := rfl

/-- For $m < 0$, every real root of `depressedQuintic m n p q` lies in exactly one of $[-u, u]$,
$(u, \infty)$, or $(-\infty, -u)$, giving $N_{\mathrm{real}} = N_{\mathrm{int}} + N_{\mathrm{ext}}$.
-/
theorem realRootCount_depressedQuintic_eq_interior_add_exterior {m : ℝ} (hm : m < 0)
    (n p q : ℝ) :
    realRootCount (depressedQuintic m n p q) =
      interiorRootCount m n p q + exteriorRootCount m n p q := by
  classical
  have hu : 0 < scaleU m := scaleU_pos hm
  let R := (depressedQuintic m n p q).roots
  have hsplit : (R.filter (fun t : ℝ ↦ -scaleU m ≤ t ∧ t ≤ scaleU m)).card +
      (R.filter (fun t : ℝ ↦ ¬(-scaleU m ≤ t ∧ t ≤ scaleU m))).card = R.card := by
    rw [← Multiset.card_add, Multiset.filter_add_not]
  have hext : R.filter (fun t : ℝ ↦ ¬(-scaleU m ≤ t ∧ t ≤ scaleU m)) =
      R.filter (fun t : ℝ ↦ scaleU m < t) + R.filter (fun t : ℝ ↦ t < -scaleU m) := by
    ext t
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
    by_cases h1 : -scaleU m ≤ t
    · by_cases h2 : t ≤ scaleU m
      · have hgt : ¬(scaleU m < t) := not_lt.2 h2
        have hlt : ¬(t < -scaleU m) := not_lt.2 h1
        simp [h1, h2, hgt, hlt]
      · have hgt : scaleU m < t := lt_of_not_ge h2
        have hlt : ¬(t < -scaleU m) := not_lt.2 h1
        simp [h1, h2, hgt, hlt]
    · have hlt : t < -scaleU m := lt_of_not_ge h1
      have hgt : ¬(scaleU m < t) := not_lt.2 (by linarith)
      simp [h1, hgt, hlt]
  rw [realRootCount, interiorRootCount, exteriorRootCount_eq, exteriorPosRootCount_eq,
    exteriorNegRootCount_eq]
  change R.card =
    (R.filter (fun t ↦ -scaleU m ≤ t ∧ t ≤ scaleU m)).card +
      ((R.filter (fun t ↦ scaleU m < t)).card + (R.filter (fun t ↦ t < -scaleU m)).card)
  rw [← Multiset.card_add, ← hext, hsplit]

private lemma mem_range_algebraMap_real_complex_iff (z : ℂ) :
    z ∈ (algebraMap ℝ ℂ).range ↔ z.im = 0 := by
  constructor
  · rintro ⟨r, rfl⟩
    simp
  · intro him
    refine ⟨z.re, ?_⟩
    apply Complex.ext
    · simp
    · simp [him]

/-- For any real polynomial $P$ of degree $5$, the real and non-real complex root counts sum to
$5$. -/
theorem five_eq_realRootCount_add_nonRealComplexRootCount {P : ℝ[X]} (hdeg : P.natDegree = 5) :
    5 = realRootCount P + nonRealComplexRootCount P := by
  classical
  let PC := P.map (algebraMap ℝ ℂ)
  have hPC_card : PC.roots.card = 5 := by
    rw [← (IsAlgClosed.splits PC).natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hdeg]
  have hsplit : (PC.roots.filter (fun z : ℂ ↦ z.im = 0)).card +
      (PC.roots.filter (fun z : ℂ ↦ z.im ≠ 0)).card = PC.roots.card := by
    rw [← Multiset.card_add]
    exact congrArg Multiset.card (Multiset.filter_add_not (fun z : ℂ ↦ z.im = 0) PC.roots)
  have hreal_filter : PC.roots.filter (fun z : ℂ ↦ z.im = 0) = P.roots.map (algebraMap ℝ ℂ) := by
    have h := filter_roots_map_range_eq_map_roots (algebraMap ℝ ℂ).injective P
    convert h using 2
    exact (mem_range_algebraMap_real_complex_iff _).symm
  rw [realRootCount, nonRealComplexRootCount, ← hPC_card, ← hsplit, hreal_filter, Multiset.card_map]

/-- Because complex conjugation permutes the non-real roots of any real polynomial without fixed
points, `nonRealComplexRootCount P` is always even. -/
theorem even_nonRealComplexRootCount (P : ℝ[X]) : Even (nonRealComplexRootCount P) := by
  classical
  let PC := P.map (algebraMap ℝ ℂ)
  let M := PC.roots.filter (fun z : ℂ ↦ z.im ≠ 0)
  have hconj_poly : PC.map (starRingEnd ℂ) = PC := by
    simp only [PC, Polynomial.map_map]
    congr 1
    ext r
    simp
  have hcount_star : ∀ z : ℂ, Multiset.count (star z) M = Multiset.count z M := by
    intro z
    have hsim : (star z).im ≠ 0 ↔ z.im ≠ 0 := by simp
    rw [Multiset.count_filter, Multiset.count_filter, count_roots, count_roots]
    by_cases h2 : z.im ≠ 0
    · have h1 : (star z).im ≠ 0 := hsim.2 h2
      rw [ite_eq_left h1, ite_eq_left h2]
      have hmul := eq_rootMultiplicity_map (starRingEnd ℂ).injective (p := PC) (a := z)
      rw [hconj_poly] at hmul
      exact hmul.symm
    · have h1 : ¬(star z).im ≠ 0 := fun h ↦ h2 (hsim.1 h)
      rw [ite_eq_right h1, ite_eq_right h2]
  let S := M.toFinset
  let Spos := S.filter (fun z : ℂ ↦ 0 < z.im)
  let Sneg := S.filter (fun z : ℂ ↦ z.im < 0)
  have hunion : Spos ∪ Sneg = S := by
    ext z
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      have him : z.im ≠ 0 := (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hz)).2
      rcases lt_or_gt_of_ne him with hlt | hgt
      · exact Or.inr ⟨hz, hlt⟩
      · exact Or.inl ⟨hz, hgt⟩
  have hdisj : Disjoint Spos Sneg :=
    Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by linarith
  have hbij : ∑ z ∈ Spos, Multiset.count z M = ∑ w ∈ Sneg, Multiset.count w M := by
    refine Finset.sum_bij (fun z _ ↦ star z) ?_ (fun _ _ _ _ h ↦ star_injective h) ?_
      (fun z _ ↦ (hcount_star z).symm)
    · intro z hz
      simp only [Spos, Sneg, S, Finset.mem_filter, Multiset.mem_toFinset, ← Multiset.count_pos]
        at hz ⊢
      rw [hcount_star]; exact ⟨hz.1, by simp [hz.2]⟩
    · intro w hw
      refine ⟨star w, ?_, star_star w⟩
      simp only [Spos, Sneg, S, Finset.mem_filter, Multiset.mem_toFinset, ← Multiset.count_pos]
        at hw ⊢
      rw [hcount_star]; exact ⟨hw.1, by simp [hw.2]⟩
  refine ⟨∑ z ∈ Spos, Multiset.count z M, ?_⟩
  rw [nonRealComplexRootCount, ← two_mul, two_mul]
  change M.card = _
  rw [← Multiset.toFinset_sum_count_eq M]
  change ∑ z ∈ S, Multiset.count z M = _
  rw [← hunion, Finset.sum_union hdisj, hbij]

/-- Every depressed real quintic has $1$, $3$, or $5$ real roots (counted with multiplicity). -/
theorem realRootCount_depressedQuintic_mem_one_three_five (m n p q : ℝ) :
    realRootCount (depressedQuintic m n p q) ∈ ({1, 3, 5} : Set ℕ) := by
  have hsum := five_eq_realRootCount_add_nonRealComplexRootCount
    (natDegree_depressedQuintic m n p q)
  obtain ⟨k, hk⟩ := even_nonRealComplexRootCount (depressedQuintic m n p q)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Every depressed real quintic has at least one real root. -/
theorem one_le_realRootCount_depressedQuintic (m n p q : ℝ) :
    1 ≤ realRootCount (depressedQuintic m n p q) := by
  have hmem := realRootCount_depressedQuintic_mem_one_three_five m n p q
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega

/-- Every depressed real quintic possesses at least one real root $t \in \mathbb{R}$. -/
theorem exists_real_root_depressedQuintic (m n p q : ℝ) :
    ∃ t : ℝ, (depressedQuintic m n p q).eval t = 0 := by
  have hpos : 0 < (depressedQuintic m n p q).roots.card :=
    lt_of_lt_of_le Nat.zero_lt_one (one_le_realRootCount_depressedQuintic m n p q)
  obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.1 hpos
  exact ⟨t, (mem_roots (monic_depressedQuintic m n p q).ne_zero).1 ht⟩

private lemma interiorRootSet_eq_toFinset (m n p q : ℝ)
    [DecidablePred (fun t : ℝ ↦ -scaleU m ≤ t ∧ t ≤ scaleU m)] :
    {t ∈ Set.Icc (-scaleU m) (scaleU m) | (depressedQuintic m n p q).eval t = 0} =
      ↑(((depressedQuintic m n p q).roots.filter
        (fun t ↦ -scaleU m ≤ t ∧ t ≤ scaleU m)).toFinset) := by
  ext t
  simp [mem_roots (monic_depressedQuintic m n p q).ne_zero, Set.mem_Icc, and_comm]

private lemma ncard_zeroSet_quinticTrigF_eq_toFinset_card {m : ℝ} (hm : m < 0) (n p q : ℝ)
    [DecidablePred (fun t : ℝ ↦ -scaleU m ≤ t ∧ t ≤ scaleU m)] :
    {θ ∈ Set.Icc 0 Real.pi | quinticTrigF m n p q θ = 0}.ncard =
      ((depressedQuintic m n p q).roots.filter
        (fun t ↦ -scaleU m ≤ t ∧ t ≤ scaleU m)).toFinset.card := by
  have hbij := bijOn_zeroSet_quinticTrigF hm n p q
  rw [interiorRootSet_eq_toFinset] at hbij
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_congr (fun θ _ ↦ scaleU m * Real.cos θ)
    (fun _ hθ ↦ hbij.mapsTo hθ) (fun _ _ h₁ h₂ h ↦ hbij.injOn h₁ h₂ h)
    (fun t ht ↦ by obtain ⟨θ, hθ, rfl⟩ := hbij.surjOn ht; exact ⟨θ, hθ, rfl⟩)

/-- For $m < 0$, the number of distinct zeros of `quinticTrigF m n p q` on $[0, \pi]$ is at most
the interior root count $N_{\mathrm{int}}$ (counted with multiplicity). -/
theorem ncard_zeroSet_quinticTrigF_le_interiorRootCount {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    {θ ∈ Set.Icc 0 Real.pi | quinticTrigF m n p q θ = 0}.ncard ≤
      interiorRootCount m n p q := by
  classical
  rw [ncard_zeroSet_quinticTrigF_eq_toFinset_card hm]
  exact Multiset.toFinset_card_le _

/-- When `depressedQuintic m n p q` has simple real roots (`roots.Nodup`) and $m < 0$, the
interior root count $N_{\mathrm{int}}$ equals the number of distinct zeros of `quinticTrigF` on
$[0, \pi]$. -/
theorem interiorRootCount_eq_ncard_zeroSet_of_nodup {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hnodup : (depressedQuintic m n p q).roots.Nodup) :
    interiorRootCount m n p q =
      {θ ∈ Set.Icc 0 Real.pi | quinticTrigF m n p q θ = 0}.ncard := by
  classical
  rw [ncard_zeroSet_quinticTrigF_eq_toFinset_card hm]
  exact (Multiset.toFinset_card_of_nodup (hnodup.filter _)).symm

/-! ### Section 4, Theorem `thm:five`: Five Real Roots -/

/-- For $m < 0$, `depressedQuintic m n p q` has five real roots if and only if
$N_{\mathrm{int}} + N_{\mathrm{ext}} = 5$. -/
theorem five_real_roots_iff {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    realRootCount (depressedQuintic m n p q) = 5 ↔
      interiorRootCount m n p q + exteriorRootCount m n p q = 5 := by
  rw [realRootCount_depressedQuintic_eq_interior_add_exterior hm n p q]

/-- `depressedQuintic m n p q` has five real roots if and only if it splits completely over
$\mathbb{R}$. -/
theorem five_real_roots_iff_splits (m n p q : ℝ) :
    realRootCount (depressedQuintic m n p q) = 5 ↔ (depressedQuintic m n p q).Splits := by
  rw [realRootCount, splits_iff_card_roots, natDegree_depressedQuintic]

private lemma zeroSet_quinticTrigF_finite (m n p q : ℝ) :
    {θ ∈ Set.Icc 0 Real.pi | quinticTrigF m n p q θ = 0}.Finite := by
  simpa only [quinticTrigF_def] using
    zeroSet_trigF_finite (trigAlpha m n) (trigBeta m p) (trigGamma m q)

private lemma five_interior_of_five_zeros {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hf0 : 0 ≤ quinticTrigF m n p q 0) (hfpi : quinticTrigF m n p q Real.pi ≤ 0)
    {θ : Fin 5 → ℝ} (hθ_mem : ∀ i, θ i ∈ Set.Icc 0 Real.pi)
    (hθ_mono : StrictMono θ) (hθ_zero : ∀ i, quinticTrigF m n p q (θ i) = 0) :
    realRootCount (depressedQuintic m n p q) = 5 ∧
      interiorRootCount m n p q = 5 ∧
      exteriorRootCount m n p q = 0 := by
  have hPu : 0 ≤ (depressedQuintic m n p q).eval (scaleU m) := by
    by_contra hlt
    push Not at hlt
    exact not_lt.2 hf0 ((quinticTrigF_zero_lt_zero_iff hm n p q).2 hlt)
  have hPmu : (depressedQuintic m n p q).eval (-scaleU m) ≤ 0 := by
    by_contra hgt
    push Not at hgt
    exact not_lt.2 hfpi ((quinticTrigF_pi_gt_zero_iff hm n p q).2 hgt)
  let Z := {φ ∈ Set.Icc 0 Real.pi | quinticTrigF m n p q φ = 0}
  have hZ_fin : Z.Finite := zeroSet_quinticTrigF_finite m n p q
  have hrange_sub : Set.range θ ⊆ Z := by
    rintro _ ⟨i, rfl⟩
    exact ⟨hθ_mem i, hθ_zero i⟩
  have hrange_card : (Set.range θ).ncard = 5 := by
    rw [Set.ncard_range_of_injective hθ_mono.injective, Nat.card_fin]
  have h5_le_int : 5 ≤ interiorRootCount m n p q := by
    calc
      5 = (Set.range θ).ncard := hrange_card.symm
      _ ≤ Z.ncard := Set.ncard_le_ncard hrange_sub hZ_fin
      _ ≤ interiorRootCount m n p q := ncard_zeroSet_quinticTrigF_le_interiorRootCount hm n p q
  have hint_le_real : interiorRootCount m n p q ≤ realRootCount (depressedQuintic m n p q) :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  have hreal_le_5 : realRootCount (depressedQuintic m n p q) ≤ 5 := by
    rw [realRootCount, ← natDegree_depressedQuintic m n p q]
    exact card_roots' _
  have hreal5 : realRootCount (depressedQuintic m n p q) = 5 := by omega
  have hint5 : interiorRootCount m n p q = 5 := by omega
  have hext0 : exteriorRootCount m n p q = 0 := by
    have hsum := realRootCount_depressedQuintic_eq_interior_add_exterior hm n p q
    omega
  exact ⟨hreal5, hint5, by linarith [hPu, hPmu]⟩

/-- Sufficient condition for all five roots of `depressedQuintic m n p q` to lie in $[-u, u]$:
when $m < 0$, $f(0) \ge 0$, $f(\pi) \le 0$, and $f$ has five strictly increasing zeros
$0 \le \theta_0 < \cdots < \theta_4 \le \pi$, we have $N_{\mathrm{real}} = 5$,
$N_{\mathrm{int}} = 5$, $N_{\mathrm{ext}} = 0$, and the five roots are precisely
$t_k = u \cos \theta_k$. -/
theorem five_real_roots_in_Icc_of_five_zeros {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hf0 : 0 ≤ quinticTrigF m n p q 0) (hfpi : quinticTrigF m n p q Real.pi ≤ 0)
    {θ : Fin 5 → ℝ} (hθ_mem : ∀ i, θ i ∈ Set.Icc 0 Real.pi)
    (hθ_mono : StrictMono θ) (hθ_zero : ∀ i, quinticTrigF m n p q (θ i) = 0) :
    realRootCount (depressedQuintic m n p q) = 5 ∧
      interiorRootCount m n p q = 5 ∧
      exteriorRootCount m n p q = 0 ∧
      (∀ i, scaleU m * Real.cos (θ i) ∈ Set.Icc (-scaleU m) (scaleU m) ∧
        (depressedQuintic m n p q).eval (scaleU m * Real.cos (θ i)) = 0) ∧
      ∀ t : ℝ, (depressedQuintic m n p q).eval t = 0 →
        ∃ i : Fin 5, t = scaleU m * Real.cos (θ i) := by
  classical
  obtain ⟨hreal5, hint5, hext0⟩ :=
    five_interior_of_five_zeros hm hf0 hfpi hθ_mem hθ_mono hθ_zero
  have hroots_item : ∀ i, scaleU m * Real.cos (θ i) ∈ Set.Icc (-scaleU m) (scaleU m) ∧
      (depressedQuintic m n p q).eval (scaleU m * Real.cos (θ i)) = 0 := fun i ↦
    ⟨(bijOn_scaleU_mul_cos hm).mapsTo (hθ_mem i),
      (quinticTrigF_eq_zero_iff hm n p q (θ i)).1 (hθ_zero i)⟩
  refine ⟨hreal5, hint5, hext0, hroots_item, fun t ht ↦ ?_⟩
  let r : Fin 5 → ℝ := fun i ↦ scaleU m * Real.cos (θ i)
  have hr_inj : Function.Injective r := fun i j hij ↦
    hθ_mono.injective ((strictAntiOn_scaleU_mul_cos hm).injOn (hθ_mem i) (hθ_mem j) hij)
  let S : Finset ℝ := Finset.univ.image r
  have hS_le : S.val ≤ (depressedQuintic m n p q).roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hxS : x ∈ S
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxS
      have hcnt1 : Multiset.count (r i) S.val = 1 :=
        Multiset.count_eq_one_of_mem S.nodup hxS
      have hmem_roots : r i ∈ (depressedQuintic m n p q).roots :=
        (mem_roots (monic_depressedQuintic m n p q).ne_zero).2 (hroots_item i).2
      have hpos_cnt : 1 ≤ Multiset.count (r i) (depressedQuintic m n p q).roots :=
        Multiset.count_pos.2 hmem_roots
      omega
    · have hcnt0 : Multiset.count x S.val = 0 := Multiset.count_eq_zero.2 hxS
      omega
  have hS_card : S.card = (depressedQuintic m n p q).roots.card := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
    exact hreal5.symm
  have hroots_eq : S.val = (depressedQuintic m n p q).roots :=
    Multiset.eq_of_le_of_card_le hS_le (by simpa using hS_card.ge)
  have ht_mem : t ∈ S := by
    rw [← Finset.mem_val, hroots_eq]
    exact (mem_roots (monic_depressedQuintic m n p q).ne_zero).2 ht
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht_mem
  exact ⟨i, rfl⟩

/-! ### Section 4, Theorem `thm:three`: Three Real Roots -/

/-- For $m < 0$, `depressedQuintic m n p q` has three real roots if and only if
$N_{\mathrm{int}} + N_{\mathrm{ext}} = 3$. -/
theorem three_real_roots_iff {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    realRootCount (depressedQuintic m n p q) = 3 ↔
      interiorRootCount m n p q + exteriorRootCount m n p q = 3 := by
  rw [realRootCount_depressedQuintic_eq_interior_add_exterior hm n p q]

/-- When `depressedQuintic m n p q` has three real roots, its remaining two roots form a single
non-real complex-conjugate pair (`nonRealComplexRootCount = 2`). -/
theorem nonRealComplexRootCount_eq_two_of_realRootCount_eq_three {m : ℝ} (n p q : ℝ)
    (hreal : realRootCount (depressedQuintic m n p q) = 3) :
    nonRealComplexRootCount (depressedQuintic m n p q) = 2 := by
  have hsum := five_eq_realRootCount_add_nonRealComplexRootCount
    (natDegree_depressedQuintic m n p q)
  omega

private lemma eval_eq_zero_mem_Icc_of_exteriorRootCount_eq_zero {m n p q : ℝ}
    (hext : exteriorRootCount m n p q = 0) (t : ℝ)
    (ht : (depressedQuintic m n p q).eval t = 0) :
    t ∈ Set.Icc (-scaleU m) (scaleU m) := by
  have hpos0 : exteriorPosRootCount m n p q = 0 := by
    rw [exteriorRootCount_eq] at hext; omega
  have hneg0 : exteriorNegRootCount m n p q = 0 := by
    rw [exteriorRootCount_eq] at hext; omega
  have hP := (monic_depressedQuintic m n p q).ne_zero
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hmem : t ∈ (depressedQuintic m n p q).roots.filter (fun s ↦ s < -scaleU m) := by
      rw [Multiset.mem_filter, mem_roots hP, IsRoot.def]
      exact ⟨ht, hlt⟩
    have hcard : 0 < exteriorNegRootCount m n p q := by
      rw [exteriorNegRootCount_eq]
      exact Multiset.card_pos_iff_exists_mem.2 ⟨t, hmem⟩
    omega
  · by_contra hgt
    push Not at hgt
    have hmem : t ∈ (depressedQuintic m n p q).roots.filter (fun s ↦ scaleU m < s) := by
      rw [Multiset.mem_filter, mem_roots hP, IsRoot.def]
      exact ⟨ht, hgt⟩
    have hcard : 0 < exteriorPosRootCount m n p q := by
      rw [exteriorPosRootCount_eq]
      exact Multiset.card_pos_iff_exists_mem.2 ⟨t, hmem⟩
    omega

/-- Scenario (a) of Theorem `thm:three`: if $N_{\mathrm{int}} = 3$ and $N_{\mathrm{ext}} = 0$,
then $N_{\mathrm{real}} = 3$ and all three real roots lie in $[-u, u]$. -/
theorem three_real_roots_scenario_a {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hint : interiorRootCount m n p q = 3) (hext : exteriorRootCount m n p q = 0) :
    realRootCount (depressedQuintic m n p q) = 3 ∧
      ∀ t : ℝ, (depressedQuintic m n p q).eval t = 0 →
        t ∈ Set.Icc (-scaleU m) (scaleU m) := by
  refine ⟨?_, eval_eq_zero_mem_Icc_of_exteriorRootCount_eq_zero hext⟩
  rw [realRootCount_depressedQuintic_eq_interior_add_exterior hm n p q, hint, hext]

/-- Generic converse for Scenario (a) of Theorem `thm:three`: under simple roots, at most one
root per exterior half-line, and non-vanishing boundary values, $N_{\mathrm{real}} = 3$ and
$N_{\mathrm{int}} = 3$ imply $f(0) \ge 0$, $f(\pi) \le 0$, and exactly three zeros of $f$ in
$[0, \pi]$. -/
theorem three_real_roots_scenario_a_converse {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hreal : realRootCount (depressedQuintic m n p q) = 3)
    (hnodup : (depressedQuintic m n p q).roots.Nodup)
    (hpos : exteriorPosRootCount m n p q ≤ 1) (hneg : exteriorNegRootCount m n p q ≤ 1)
    (hf0 : quinticTrigF m n p q 0 ≠ 0) (hfpi : quinticTrigF m n p q Real.pi ≠ 0)
    (hint : interiorRootCount m n p q = 3) :
    0 ≤ quinticTrigF m n p q 0 ∧
      quinticTrigF m n p q Real.pi ≤ 0 ∧
      {θ ∈ Set.Icc 0 Real.pi | quinticTrigF m n p q θ = 0}.ncard = 3 := by
  have hext : exteriorRootCount m n p q = 0 := by
    have hsum := realRootCount_depressedQuintic_eq_interior_add_exterior hm n p q
    omega
  have hpos0 : exteriorPosRootCount m n p q = 0 := by
    rw [exteriorRootCount_eq] at hext; omega
  have hneg0 : exteriorNegRootCount m n p q = 0 := by
    rw [exteriorRootCount_eq] at hext; omega
  have hf0_nonneg : 0 ≤ quinticTrigF m n p q 0 := by
    by_contra hlt
    push Not at hlt
    have h1 := (exteriorPosRootCount_eq_one_iff_of_le_one hm hpos hf0).2 hlt
    omega
  have hfpi_nonpos : quinticTrigF m n p q Real.pi ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have h1 := (exteriorNegRootCount_eq_one_iff_of_le_one hm hneg hfpi).2 hgt
    omega
  refine ⟨hf0_nonneg, hfpi_nonpos, ?_⟩
  rw [← interiorRootCount_eq_ncard_zeroSet_of_nodup hm hnodup, hint]

private lemma multiset_prod_sub_sign_parity (M : Multiset ℝ) (x : ℝ) (hx : x ∉ M) :
    (0 < (M.map (fun r ↦ x - r)).prod ∧ Even (M.filter (fun r ↦ x < r)).card) ∨
      ((M.map (fun r ↦ x - r)).prod < 0 ∧ Odd (M.filter (fun r ↦ x < r)).card) := by
  induction M using Multiset.induction_on with
  | empty =>
    simp
  | @cons a M ih =>
    have hxa : x ≠ a := fun h ↦ hx (by simp [h])
    have hxM : x ∉ M := fun h ↦ hx (Multiset.mem_cons_of_mem h)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.filter_cons]
    rcases lt_or_gt_of_ne hxa with hlt | hgt
    · have hsub : x - a < 0 := sub_neg.2 hlt
      simp only [hlt, ↓reduceIte, Multiset.card_add, Multiset.card_singleton]
      rcases ih hxM with ⟨hprod, heven⟩ | ⟨hprod, hodd⟩
      · exact Or.inr ⟨mul_neg_of_neg_of_pos hsub hprod,
          by rw [add_comm]; exact heven.add_one⟩
      · exact Or.inl ⟨mul_pos_of_neg_of_neg hsub hprod,
          by rw [add_comm]; exact hodd.add_one⟩
    · have hnot : ¬(x < a) := not_lt.2 hgt.le
      have hsub : 0 < x - a := sub_pos.2 hgt
      simp only [hnot, ↓reduceIte, zero_add]
      rcases ih hxM with ⟨hprod, heven⟩ | ⟨hprod, hodd⟩
      · exact Or.inl ⟨mul_pos hsub hprod, heven⟩
      · exact Or.inr ⟨mul_neg_of_pos_of_neg hsub hprod, hodd⟩

private lemma monic_no_real_roots_eval_pos {Q : ℝ[X]} (hQmon : Q.Monic) (hQroots : Q.roots = 0)
    (x : ℝ) : 0 < Q.eval x := by
  by_contra hle
  push Not at hle
  have hR : ∃ R > x, 0 < Q.eval R := by
    let B := ∑ i ∈ Finset.range Q.natDegree, |Q.coeff i| + 1
    let R := max (x + 1) B
    have hB1 : 1 ≤ B := by
      have : 0 ≤ ∑ i ∈ Finset.range Q.natDegree, |Q.coeff i| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hR1 : 1 ≤ R := le_trans hB1 (le_max_right _ _)
    have hR0 : 0 ≤ R := le_trans zero_le_one hR1
    refine ⟨R, lt_of_lt_of_le (lt_add_one x) (le_max_left _ _), ?_⟩
    rw [eval_eq_sum_range, Finset.sum_range_succ, hQmon.coeff_natDegree, one_mul]
    rcases Nat.eq_zero_or_pos Q.natDegree with hd0 | hdpos
    · simp [hd0]
    · have hsum_bound : |∑ i ∈ Finset.range Q.natDegree, Q.coeff i * R ^ i| ≤
          (∑ i ∈ Finset.range Q.natDegree, |Q.coeff i|) * R ^ (Q.natDegree - 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
        rw [abs_mul, abs_pow, abs_of_nonneg hR0]
        have hi_le : i ≤ Q.natDegree - 1 := by have := Finset.mem_range.1 hi; omega
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 hi_le) (abs_nonneg _)
      have hlead : B * R ^ (Q.natDegree - 1) ≤ R ^ Q.natDegree := by
        conv_rhs => rw [show Q.natDegree = (Q.natDegree - 1) + 1 by omega, pow_succ']
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have hpow_pos : 0 < R ^ (Q.natDegree - 1) := by positivity
      have hsum_neg := (neg_abs_le (∑ i ∈ Finset.range Q.natDegree, Q.coeff i * R ^ i)).trans'
        (neg_le_neg hsum_bound)
      dsimp only [B] at hlead
      nlinarith
  obtain ⟨R, hxR, hQR⟩ := hR
  obtain ⟨r, _, hQr⟩ := intermediate_value_Icc hxR.le
    Q.differentiable.continuous.continuousOn ⟨hle, hQR.le⟩
  have hr_mem : r ∈ Q.roots := (mem_roots hQmon.ne_zero).2 hQr
  rw [hQroots] at hr_mem
  exact Multiset.notMem_zero r hr_mem

private lemma monic_eval_sign_parity {P : ℝ[X]} (hmon : P.Monic) {x : ℝ} (hx : P.eval x ≠ 0) :
    (0 < P.eval x ∧ Even (P.roots.filter (fun r ↦ x < r)).card) ∨
      (P.eval x < 0 ∧ Odd (P.roots.filter (fun r ↦ x < r)).card) := by
  obtain ⟨Q, hPQ, _, hQroots⟩ := exists_prod_multiset_X_sub_C_mul P
  have hQmon : Q.Monic :=
    (monic_multisetProd_X_sub_C P.roots).of_mul_monic_left (by rwa [hPQ])
  have hQpos : 0 < Q.eval x := monic_no_real_roots_eval_pos hQmon hQroots x
  have hx_not_mem : x ∉ P.roots := fun hmem ↦ hx ((mem_roots hmon.ne_zero).1 hmem)
  have heval_prod : P.eval x = (P.roots.map (fun r ↦ x - r)).prod * Q.eval x := by
    conv_lhs => rw [← hPQ]
    rw [eval_mul, eval_multiset_prod, Multiset.map_map]
    simp
  rw [heval_prod]
  rcases multiset_prod_sub_sign_parity P.roots x hx_not_mem with ⟨hpos, heven⟩ | ⟨hneg, hodd⟩
  · exact Or.inl ⟨mul_pos hpos hQpos, heven⟩
  · exact Or.inr ⟨mul_neg_of_neg_of_pos hneg hQpos, hodd⟩

/-- Scenario (b) of Theorem `thm:three`: if `depressedQuintic m n p q` has three real roots and
$f(0) < 0$ while $f(\pi) > 0$, then $N_{\mathrm{int}} = 1$, $N_{\mathrm{ext}}^+ = 1$,
$N_{\mathrm{ext}}^- = 1$, and $N_{\mathrm{ext}} = 2$. -/
theorem three_real_roots_scenario_b {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hreal : realRootCount (depressedQuintic m n p q) = 3)
    (hf0 : quinticTrigF m n p q 0 < 0) (hfpi : 0 < quinticTrigF m n p q Real.pi) :
    interiorRootCount m n p q = 1 ∧
      exteriorPosRootCount m n p q = 1 ∧
      exteriorNegRootCount m n p q = 1 ∧
      exteriorRootCount m n p q = 2 := by
  classical
  have hPu : (depressedQuintic m n p q).eval (scaleU m) < 0 :=
    (quinticTrigF_zero_lt_zero_iff hm n p q).1 hf0
  have hPmu : 0 < (depressedQuintic m n p q).eval (-scaleU m) :=
    (quinticTrigF_pi_gt_zero_iff hm n p q).1 hfpi
  have hodd_pos : Odd (exteriorPosRootCount m n p q) := by
    rw [exteriorPosRootCount_eq]
    rcases monic_eval_sign_parity (monic_depressedQuintic m n p q) hPu.ne with ⟨hpos, _⟩ | ⟨_, hodd⟩
    · linarith
    · exact hodd
  have hodd_neg : Odd (exteriorNegRootCount m n p q) := by
    have hnot_mem : -scaleU m ∉ (depressedQuintic m n p q).roots := fun hmem ↦
      hPmu.ne' ((mem_roots (monic_depressedQuintic m n p q).ne_zero).1 hmem)
    have hpart : ((depressedQuintic m n p q).roots.filter (fun r : ℝ ↦ r < -scaleU m)).card +
        ((depressedQuintic m n p q).roots.filter (fun r : ℝ ↦ ¬(r < -scaleU m))).card =
        (depressedQuintic m n p q).roots.card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    have hgt_eq : (depressedQuintic m n p q).roots.filter (fun r : ℝ ↦ ¬(r < -scaleU m)) =
        (depressedQuintic m n p q).roots.filter (fun r : ℝ ↦ -scaleU m < r) := by
      ext r
      rw [Multiset.count_filter, Multiset.count_filter]
      by_cases hr : r = -scaleU m
      · subst hr; simp [hnot_mem]
      · have hiff : ¬(r < -scaleU m) ↔ -scaleU m < r := by
          rcases lt_trichotomy r (-scaleU m) with h1 | rfl | h3
          · simp [h1, not_lt.2 h1.le]
          · exact (hr rfl).elim
          · simp [h3, not_lt.2 h3.le]
        simp [hiff]
    rw [hgt_eq] at hpart
    rcases monic_eval_sign_parity (monic_depressedQuintic m n p q) hPmu.ne' with
      ⟨_, heven⟩ | ⟨hneg, _⟩
    · obtain ⟨k, hk⟩ := heven
      rw [exteriorNegRootCount_eq]
      have hcard3 : (depressedQuintic m n p q).roots.card = 3 := hreal
      refine ⟨((depressedQuintic m n p q).roots.filter (fun r : ℝ ↦ r < -scaleU m)).card / 2, ?_⟩
      omega
    · linarith
  have hsum := realRootCount_depressedQuintic_eq_interior_add_exterior hm n p q
  rw [exteriorRootCount_eq] at hsum
  obtain ⟨k₁, hk₁⟩ := hodd_pos
  obtain ⟨k₂, hk₂⟩ := hodd_neg
  have hpos1 : exteriorPosRootCount m n p q = 1 := by omega
  have hneg1 : exteriorNegRootCount m n p q = 1 := by omega
  have hext2 : exteriorRootCount m n p q = 2 := by rw [exteriorRootCount_eq, hpos1, hneg1]
  have hint1 : interiorRootCount m n p q = 1 := by omega
  exact ⟨hint1, hpos1, hneg1, hext2⟩

/-- Scenario (c) of Theorem `thm:three`: in the generic case with three real roots,
$N_{\mathrm{int}} = 2$ and $N_{\mathrm{ext}} = 1$ if and only if strictly one of $f(0) < 0$ or
$f(\pi) > 0$ holds. -/
theorem three_real_roots_scenario_c {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hreal : realRootCount (depressedQuintic m n p q) = 3)
    (hpos : exteriorPosRootCount m n p q ≤ 1) (hneg : exteriorNegRootCount m n p q ≤ 1)
    (hf0 : quinticTrigF m n p q 0 ≠ 0) (hfpi : quinticTrigF m n p q Real.pi ≠ 0) :
    (interiorRootCount m n p q = 2 ∧ exteriorRootCount m n p q = 1) ↔
      Xor (quinticTrigF m n p q 0 < 0) (0 < quinticTrigF m n p q Real.pi) := by
  have hsum := realRootCount_depressedQuintic_eq_interior_add_exterior hm n p q
  have hind := exteriorRootCount_eq_indicators hm hpos hneg hf0 hfpi
  rw [Xor]
  by_cases h1 : quinticTrigF m n p q 0 < 0 <;> by_cases h2 : 0 < quinticTrigF m n p q Real.pi
  · simp only [h1, h2, ↓reduceIte, not_true_eq_false, and_false, or_self, iff_false,
      not_and] at hind ⊢; omega
  · simp only [h1, h2, ↓reduceIte, not_false_eq_true, and_self, false_and, or_false,
      iff_true] at hind ⊢; omega
  · simp only [h1, h2, ↓reduceIte, not_false_eq_true, and_self, false_and, false_or,
      iff_true] at hind ⊢; omega
  · simp only [h1, h2, ↓reduceIte, false_and, or_self, iff_false, not_and] at hind ⊢; omega

/-! ### Section 4, Theorem `thm:one`: One Real Root -/

/-- For $m < 0$, `depressedQuintic m n p q` has a unique real root if and only if
$N_{\mathrm{int}} + N_{\mathrm{ext}} = 1$. -/
theorem one_real_root_iff {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    realRootCount (depressedQuintic m n p q) = 1 ↔
      interiorRootCount m n p q + exteriorRootCount m n p q = 1 := by
  rw [realRootCount_depressedQuintic_eq_interior_add_exterior hm n p q]

/-- When `depressedQuintic m n p q` has a unique real root, its remaining four roots form two
non-real complex-conjugate pairs (`nonRealComplexRootCount = 4`). -/
theorem nonRealComplexRootCount_eq_four_of_realRootCount_eq_one {m : ℝ} (n p q : ℝ)
    (hreal : realRootCount (depressedQuintic m n p q) = 1) :
    nonRealComplexRootCount (depressedQuintic m n p q) = 4 := by
  have hsum := five_eq_realRootCount_add_nonRealComplexRootCount
    (natDegree_depressedQuintic m n p q)
  omega

private lemma zeroSet_eq_empty_of_interiorRootCount_eq_zero {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hint0 : interiorRootCount m n p q = 0) :
    {θ ∈ Set.Icc 0 Real.pi | quinticTrigF m n p q θ = 0} = ∅ := by
  have hzero_le := ncard_zeroSet_quinticTrigF_le_interiorRootCount hm n p q
  rw [← Set.ncard_eq_zero (zeroSet_quinticTrigF_finite m n p q)]
  omega

private lemma eval_eq_zero_mem_Iio_of_interior_and_pos_zero {m n p q : ℝ}
    (hint0 : interiorRootCount m n p q = 0) (hpos0 : exteriorPosRootCount m n p q = 0)
    (t : ℝ) (ht : (depressedQuintic m n p q).eval t = 0) :
    t ∈ Set.Iio (-scaleU m) := by
  have hP := (monic_depressedQuintic m n p q).ne_zero
  by_contra hnot
  rw [Set.mem_Iio, not_lt] at hnot
  by_cases hle : t ≤ scaleU m
  · have hmem : t ∈ (depressedQuintic m n p q).roots.filter
        (fun s ↦ -scaleU m ≤ s ∧ s ≤ scaleU m) := by
      rw [Multiset.mem_filter, mem_roots hP, IsRoot.def]; exact ⟨ht, hnot, hle⟩
    have hpos : 0 < interiorRootCount m n p q := Multiset.card_pos_iff_exists_mem.2 ⟨t, hmem⟩
    omega
  · push Not at hle
    have hmem : t ∈ (depressedQuintic m n p q).roots.filter (fun s ↦ scaleU m < s) := by
      rw [Multiset.mem_filter, mem_roots hP, IsRoot.def]; exact ⟨ht, hle⟩
    have hpos : 0 < exteriorPosRootCount m n p q := by
      rw [exteriorPosRootCount_eq]; exact Multiset.card_pos_iff_exists_mem.2 ⟨t, hmem⟩
    omega

private lemma eval_eq_zero_mem_Ioi_of_interior_and_neg_zero {m n p q : ℝ}
    (hint0 : interiorRootCount m n p q = 0) (hneg0 : exteriorNegRootCount m n p q = 0)
    (t : ℝ) (ht : (depressedQuintic m n p q).eval t = 0) :
    t ∈ Set.Ioi (scaleU m) := by
  have hP := (monic_depressedQuintic m n p q).ne_zero
  by_contra hnot
  rw [Set.mem_Ioi, not_lt] at hnot
  by_cases hge : -scaleU m ≤ t
  · have hmem : t ∈ (depressedQuintic m n p q).roots.filter
        (fun s ↦ -scaleU m ≤ s ∧ s ≤ scaleU m) := by
      rw [Multiset.mem_filter, mem_roots hP, IsRoot.def]; exact ⟨ht, hge, hnot⟩
    have hpos : 0 < interiorRootCount m n p q := Multiset.card_pos_iff_exists_mem.2 ⟨t, hmem⟩
    omega
  · push Not at hge
    have hmem : t ∈ (depressedQuintic m n p q).roots.filter (fun s ↦ s < -scaleU m) := by
      rw [Multiset.mem_filter, mem_roots hP, IsRoot.def]; exact ⟨ht, hge⟩
    have hpos : 0 < exteriorNegRootCount m n p q := by
      rw [exteriorNegRootCount_eq]; exact Multiset.card_pos_iff_exists_mem.2 ⟨t, hmem⟩
    omega

/-- Scenario (a) of Theorem `thm:one`: if $N_{\mathrm{real}} = 1$ and $f$ has one zero in
$[0, \pi]$, then $N_{\mathrm{int}} = 1$, $N_{\mathrm{ext}} = 0$, and the unique real root lies
in $[-u, u]$. -/
theorem one_real_root_scenario_a {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hreal : realRootCount (depressedQuintic m n p q) = 1)
    (hzero : {θ ∈ Set.Icc 0 Real.pi | quinticTrigF m n p q θ = 0}.ncard = 1) :
    interiorRootCount m n p q = 1 ∧
      exteriorRootCount m n p q = 0 ∧
      ∀ t : ℝ, (depressedQuintic m n p q).eval t = 0 →
        t ∈ Set.Icc (-scaleU m) (scaleU m) := by
  have hle_int := ncard_zeroSet_quinticTrigF_le_interiorRootCount hm n p q
  have hsum := realRootCount_depressedQuintic_eq_interior_add_exterior hm n p q
  have hint1 : interiorRootCount m n p q = 1 := by omega
  have hext0 : exteriorRootCount m n p q = 0 := by omega
  exact ⟨hint1, hext0, eval_eq_zero_mem_Icc_of_exteriorRootCount_eq_zero hext0⟩

/-- Scenario (b) of Theorem `thm:one`: if $N_{\mathrm{real}} = 1$ and $f(\pi) > 0$, then $f$ has
no zeros in $[0, \pi]$, $N_{\mathrm{int}} = 0$, $N_{\mathrm{ext}}^- = 1$, $N_{\mathrm{ext}}^+ = 0$,
and the unique real root lies in $(-\infty, -u)$. -/
theorem one_real_root_scenario_b {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hreal : realRootCount (depressedQuintic m n p q) = 1)
    (hfpi : 0 < quinticTrigF m n p q Real.pi) :
    {θ ∈ Set.Icc 0 Real.pi | quinticTrigF m n p q θ = 0} = ∅ ∧
      interiorRootCount m n p q = 0 ∧
      exteriorNegRootCount m n p q = 1 ∧
      exteriorPosRootCount m n p q = 0 ∧
      ∀ t : ℝ, (depressedQuintic m n p q).eval t = 0 →
        t ∈ Set.Iio (-scaleU m) := by
  obtain ⟨t₀, ht₀_lt, hPt₀⟩ := exists_root_Iio_of_quinticTrigF_pi_gt_zero hm hfpi
  have ht₀_mem : t₀ ∈ (depressedQuintic m n p q).roots.filter (fun s ↦ s < -scaleU m) := by
    rw [Multiset.mem_filter, mem_roots (monic_depressedQuintic m n p q).ne_zero, IsRoot.def]
    exact ⟨hPt₀, ht₀_lt⟩
  have hneg_ge1 : 1 ≤ exteriorNegRootCount m n p q := by
    rw [exteriorNegRootCount_eq]; exact Multiset.card_pos_iff_exists_mem.2 ⟨t₀, ht₀_mem⟩
  have hsum := realRootCount_depressedQuintic_eq_interior_add_exterior hm n p q
  rw [exteriorRootCount_eq] at hsum
  have hneg1 : exteriorNegRootCount m n p q = 1 := by omega
  have hint0 : interiorRootCount m n p q = 0 := by omega
  have hpos0 : exteriorPosRootCount m n p q = 0 := by omega
  exact ⟨zeroSet_eq_empty_of_interiorRootCount_eq_zero hm hint0, hint0, hneg1, hpos0,
    eval_eq_zero_mem_Iio_of_interior_and_pos_zero hint0 hpos0⟩

/-- Scenario (c) of Theorem `thm:one`: if $N_{\mathrm{real}} = 1$ and $f(0) < 0$, then $f$ has no
zeros in $[0, \pi]$, $N_{\mathrm{int}} = 0$, $N_{\mathrm{ext}}^+ = 1$, $N_{\mathrm{ext}}^- = 0$,
and the unique real root lies in $(u, \infty)$. -/
theorem one_real_root_scenario_c {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hreal : realRootCount (depressedQuintic m n p q) = 1)
    (hf0 : quinticTrigF m n p q 0 < 0) :
    {θ ∈ Set.Icc 0 Real.pi | quinticTrigF m n p q θ = 0} = ∅ ∧
      interiorRootCount m n p q = 0 ∧
      exteriorPosRootCount m n p q = 1 ∧
      exteriorNegRootCount m n p q = 0 ∧
      ∀ t : ℝ, (depressedQuintic m n p q).eval t = 0 →
        t ∈ Set.Ioi (scaleU m) := by
  obtain ⟨t₀, ht₀_gt, hPt₀⟩ := exists_root_Ioi_of_quinticTrigF_zero_lt_zero hm hf0
  have ht₀_mem : t₀ ∈ (depressedQuintic m n p q).roots.filter (fun s ↦ scaleU m < s) := by
    rw [Multiset.mem_filter, mem_roots (monic_depressedQuintic m n p q).ne_zero, IsRoot.def]
    exact ⟨hPt₀, ht₀_gt⟩
  have hpos_ge1 : 1 ≤ exteriorPosRootCount m n p q := by
    rw [exteriorPosRootCount_eq]; exact Multiset.card_pos_iff_exists_mem.2 ⟨t₀, ht₀_mem⟩
  have hsum := realRootCount_depressedQuintic_eq_interior_add_exterior hm n p q
  rw [exteriorRootCount_eq] at hsum
  have hpos1 : exteriorPosRootCount m n p q = 1 := by omega
  have hint0 : interiorRootCount m n p q = 0 := by omega
  have hneg0 : exteriorNegRootCount m n p q = 0 := by omega
  exact ⟨zeroSet_eq_empty_of_interiorRootCount_eq_zero hm hint0, hint0, hpos1, hneg0,
    eval_eq_zero_mem_Ioi_of_interior_and_neg_zero hint0 hneg0⟩

/-! ### Section 4.1: Practical Decision Procedure -/

/-- Six-step generic classification formula (Section 4.1): for $m < 0$, when the depressed
quintic has simple real roots, at most one root per exterior half-line, and $f(0), f(\pi) \ne 0$,
the real root count equals
$\#\{\theta \in [0, \pi] \mid f(\theta) = 0\} + \mathbf{1}_{f(0) < 0} + \mathbf{1}_{f(\pi) > 0}$
and lies in $\{1, 3, 5\}$. -/
theorem classifyQuinticRoots_generic {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hnodup : (depressedQuintic m n p q).roots.Nodup)
    (hpos : exteriorPosRootCount m n p q ≤ 1) (hneg : exteriorNegRootCount m n p q ≤ 1)
    (hf0 : quinticTrigF m n p q 0 ≠ 0) (hfpi : quinticTrigF m n p q Real.pi ≠ 0) :
    realRootCount (depressedQuintic m n p q) =
      {θ ∈ Set.Icc 0 Real.pi | quinticTrigF m n p q θ = 0}.ncard +
        (if quinticTrigF m n p q 0 < 0 then 1 else 0) +
        (if 0 < quinticTrigF m n p q Real.pi then 1 else 0) ∧
      ({θ ∈ Set.Icc 0 Real.pi | quinticTrigF m n p q θ = 0}.ncard +
        (if quinticTrigF m n p q 0 < 0 then 1 else 0) +
        (if 0 < quinticTrigF m n p q Real.pi then 1 else 0)) ∈ ({1, 3, 5} : Set ℕ) := by
  have heq : realRootCount (depressedQuintic m n p q) =
      {θ ∈ Set.Icc 0 Real.pi | quinticTrigF m n p q θ = 0}.ncard +
        (if quinticTrigF m n p q 0 < 0 then 1 else 0) +
        (if 0 < quinticTrigF m n p q Real.pi then 1 else 0) := by
    rw [realRootCount_depressedQuintic_eq_interior_add_exterior hm n p q,
      interiorRootCount_eq_ncard_zeroSet_of_nodup hm hnodup,
      exteriorRootCount_eq_indicators hm hpos hneg hf0 hfpi, add_assoc]
  exact ⟨heq, heq ▸ realRootCount_depressedQuintic_mem_one_three_five m n p q⟩

end Papers.arxiv_2603_28352

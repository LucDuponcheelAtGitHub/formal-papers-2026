module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonino Favano, Mohammadamin Baniasadi,
   Ian Zieder, Luca Barletta, Alex Dytso, "The Binomial Channel: On Capacity, Optimal Inputs,
   and Beta-Binomial Approximation", arXiv:2607.02683 (v2), https://arxiv.org/abs/2607.02683v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2607_02683.Defs
public import Papers.arxiv_2607_02683.Estimation

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.Polynomial.Bernstein
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Structural Properties and Exact Small-$n$ Solutions for Optimal Binomial Inputs

Discreteness and support-cardinality upper bounds via Rolle's theorem and curvature-polynomial root
counting (Section VI-A Proposition 7 and Section VI-F Theorem 6), full rank of the binomial kernel
matrix, output injectivity, strict concavity on finite-support priors, and uniqueness of the
capacity-achieving input distribution $P_{X^\star}$ (Section VI-B Proposition 8, Theorem, and
Corollary), reflection symmetry (Section VI-C), endpoint inclusion $\{0, 1\} \subseteq
\mathsf{supp}(P_{X^\star})$, boundary-output capacity formula, and boundary interval support
localization (Section VI-D), and exact closed-form capacities and optimal input/output laws for
$n \in \{1, 2, 3\}$ (Section VI-G, Table I, and Appendix C) for Favano, Baniasadi, Zieder,
Barletta, and Dytso (`arXiv:2607.02683v2`), formalized under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2607_02683
open Filter InformationTheory MeasureTheory Polynomial ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Polynomial ProbabilityTheory Topology unitInterval

private lemma zero_ne_one_I : (0 : I) ≠ 1 := fun h ↦ zero_ne_one (congrArg Subtype.val h)
private lemma fin_strictMono {m : ℕ} {f : Fin m → ℝ}
    (h : ∀ i (hi : i + 1 < m), f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩) : StrictMono f := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij; change i < j at hij
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    exacts [h i hj, (ih (by omega) hlt).trans (h j hj)]
private lemma measure_eq_of_measureReal_eq {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {s : Set α} (h : μ₁.real s = μ₂.real s) :
    μ₁ s = μ₂ s := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ s),
    ← ENNReal.ofReal_toReal (measure_ne_top μ₂ s), ← Measure.real, ← Measure.real, h]
private lemma measure_singleton_eq_of_real {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (x : α) {r : ℝ} (hr : μ.real {x} = r) : μ {x} = ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x}), ← Measure.real, hr]
private lemma infoDensityReal_eq_capacity_of_mem_support {n : ℕ} {μ : Measure I} (hμ : IsCAID n μ)
    {x : I} (hx : x ∈ μ.support) :
    infoDensityReal n (optimalOutput n) (x : ℝ) = binomialCapacity n := by
  rw [infoDensityReal_coe, ← mem_activeSet_iff]; exact support_subset_activeSet_of_isCAID hμ hx

/-! ### 1. Discreteness, Proposition 7, and Theorem 6 ($n / 2$ support bound) -/
private lemma zeros_iteratedDeriv_two_subset_roots {n : ℕ} (hn : 1 ≤ n) :
    {x : ℝ | iteratedDeriv 2 (infoDensityReal n (optimalOutput n)) x = 0} ∩ Set.Ioo 0 1 ⊆
      ((infoDensityCurvaturePoly n (optimalOutput n)).roots.toFinset : Set ℝ) := by
  let P := infoDensityCurvaturePoly n (optimalOutput n)
  have hP0 : P ≠ 0 := fun h0 ↦ (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) <| by
    have hev := eval_zero_infoDensityCurvaturePoly n (optimalOutput n)
    rw [show infoDensityCurvaturePoly n (optimalOutput n) = P from rfl, h0, eval_zero] at hev
    exact hev.symm
  exact fun x ⟨hx0, hxI⟩ ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0, IsRoot.def,
      ← mul_iteratedDeriv_two_infoDensityReal_eq_eval
        (fun _ hy ↦ optimalOutput_singleton_ne_zero hy) hxI, hx0, mul_zero]
/-- For `n ≥ 1`, `iteratedDeriv 2 (infoDensityReal n (optimalOutput n))` has finitely many zeros in
`(0, 1)`. -/
theorem finite_zeros_iteratedDeriv_two_infoDensityReal {n : ℕ} (hn : 1 ≤ n) :
    ({x : ℝ | iteratedDeriv 2 (infoDensityReal n (optimalOutput n)) x = 0} ∩
      Set.Ioo 0 1).Finite :=
  (infoDensityCurvaturePoly n (optimalOutput n)).roots.toFinset.finite_toSet.subset
    (zeros_iteratedDeriv_two_subset_roots hn)
/-- For `n ≥ 1`, `iteratedDeriv 2 (infoDensityReal n (optimalOutput n))` has at most `n` zeros in
`(0, 1)`. -/
theorem zeroCount_iteratedDeriv_two_infoDensityReal_le {n : ℕ} (hn : 1 ≤ n) :
    zeroCount (Set.Ioo 0 1) (iteratedDeriv 2 (infoDensityReal n (optimalOutput n))) ≤ n := by
  let P := infoDensityCurvaturePoly n (optimalOutput n); rw [zeroCount_def]
  exact (Set.ncard_le_ncard (zeros_iteratedDeriv_two_subset_roots hn)
    P.roots.toFinset.finite_toSet).trans <| (Set.ncard_coe_finset _).trans_le <|
      (Multiset.toFinset_card_le _).trans <|
        (Polynomial.card_roots' P).trans (natDegree_infoDensityCurvaturePoly_le n (optimalOutput n))
private lemma exists_strictMono_zeros_iteratedDeriv_two {n k : ℕ} (hk : 2 ≤ k)
    {a : Fin (k + 1) → ℝ} (ha_mono : StrictMono a) (ha0 : 0 ≤ a 0) (hak : a (Fin.last k) ≤ 1)
    (ha_zero : ∀ j : Fin (k + 1), infoDensityReal n (optimalOutput n) (a j) = binomialCapacity n) :
    ∃ d : Fin (2 * k - 2) → ℝ, StrictMono d ∧ (∀ s, d s ∈ Set.Ioo (a 0) (a (Fin.last k))) ∧
      (∀ s, iteratedDeriv 2 (infoDensityReal n (optimalOutput n)) (d s) = 0) := by
  let g := infoDensityReal n (optimalOutput n)
  have hg_cont : Continuous g := by
    change Continuous fun x ↦ infoDensityReal n (optimalOutput n) x; simp_rw [infoDensityReal_def]
    exact (continuous_infoDensity_optimalOutput n).comp continuous_projIcc
  have hg_max {x : ℝ} (hx : g x = binomialCapacity n) : deriv g x = 0 :=
    IsLocalMax.deriv_eq_zero (Eventually.of_forall fun z ↦ by
      rw [hx]; dsimp [g]; rw [infoDensityReal_def]; exact infoDensity_optimalOutput_le n _)
  choose b hb_mem hb_zero using fun i : Fin k ↦ exists_deriv_eq_zero (ha_mono i.castSucc_lt_succ)
    hg_cont.continuousOn ((ha_zero i.castSucc).trans (ha_zero i.succ).symm)
  have hk1 : k - 1 < k := by omega
  let c : ℕ → ℝ := fun r ↦ if r % 2 = 0
    then b ⟨min (r / 2) (k - 1), (min_le_right _ _).trans_lt hk1⟩
    else a ⟨min (r / 2 + 1) k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hc_lt_succ {r : ℕ} (hr : r < 2 * k - 2) : c r < c (r + 1) := by
    dsimp only [c]; by_cases he : r % 2 = 0
    · let idx : Fin k := ⟨min (r / 2) (k - 1), (min_le_right _ _).trans_lt hk1⟩
      have hidx : (⟨min ((r + 1) / 2 + 1) k, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
          Fin (k + 1)) = idx.succ := Fin.ext (by dsimp [idx]; omega)
      simp only [he, ↓reduceIte, show ¬ (r + 1) % 2 = 0 by omega, hidx]; exact (hb_mem idx).2
    · let idx : Fin k := ⟨min ((r + 1) / 2) (k - 1), (min_le_right _ _).trans_lt hk1⟩
      have hidx : (⟨min (r / 2 + 1) k, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
          Fin (k + 1)) = idx.castSucc := Fin.ext (by dsimp [idx]; omega)
      simp only [he, ↓reduceIte, show (r + 1) % 2 = 0 by omega, hidx]; exact (hb_mem idx).1
  have hc_mem {r : ℕ} (hr : r < 2 * k - 1) : c r ∈ Set.Ioo (a 0) (a (Fin.last k)) := by
    dsimp only [c]; split_ifs with he
    · let idx : Fin k := ⟨min (r / 2) (k - 1), (min_le_right _ _).trans_lt hk1⟩
      exact ⟨lt_of_le_of_lt (ha_mono.monotone (Fin.zero_le _)) (hb_mem idx).1,
        lt_of_lt_of_le (hb_mem idx).2 (ha_mono.monotone (Fin.le_last _))⟩
    · exact ⟨ha_mono (by simp [Fin.lt_def]; omega), ha_mono (by simp [Fin.lt_def]; omega)⟩
  have hc_zero (r : ℕ) : deriv g (c r) = 0 := by
    dsimp only [c]; split_ifs; exacts [hb_zero _, hg_max (ha_zero _)]
  have hd_diff : DifferentiableOn ℝ (deriv g) (Set.Ioo 0 1) := fun x hx ↦
    (differentiableAt_deriv_infoDensityReal
      (fun _ hy ↦ optimalOutput_singleton_ne_zero hy) hx).differentiableWithinAt
  choose d hd_mem hd_zero using fun s : Fin (2 * k - 2) ↦ exists_deriv_eq_zero (hc_lt_succ s.2)
    (hd_diff.continuousOn.mono fun z hz ↦
      ⟨lt_of_le_of_lt ha0 (lt_of_lt_of_le (hc_mem (by have := s.2; omega)).1 hz.1),
        lt_of_le_of_lt hz.2 (lt_of_lt_of_le (hc_mem (by have := s.2; omega)).2 hak)⟩)
    ((hc_zero s.1).trans (hc_zero (s.1 + 1)).symm)
  refine ⟨d, fin_strictMono fun i hi ↦ lt_trans (hd_mem ⟨i, by omega⟩).2 (hd_mem ⟨i + 1, hi⟩).1,
    fun s ↦ ⟨lt_trans (hc_mem (by have := s.2; omega)).1 (hd_mem s).1,
      lt_trans (hd_mem s).2 (hc_mem (by have := s.2; omega)).2⟩, fun s ↦ ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]; exact hd_zero s
private lemma card_subset_activeSet_le {n : ℕ} (hn : 1 ≤ n) {F : Finset I}
    (hF : (F : Set I) ⊆ activeSet n) : F.card ≤ 2 +
      zeroCount (Set.Ioo 0 1) (iteratedDeriv 2 (infoDensityReal n (optimalOutput n))) / 2 := by
  rcases lt_or_ge F.card 3 with hlt | hge; · omega
  set k := F.card - 1
  have hk2 : 2 ≤ k := by omega
  have hcard : F.card = k + 1 := by omega
  let e := F.orderEmbOfFin hcard
  obtain ⟨d, hd_mono, hd_mem, hd_zero⟩ :=
    exists_strictMono_zeros_iteratedDeriv_two (n := n) hk2 (a := fun j ↦ (e j : ℝ))
      (fun _ _ hij ↦ e.strictMono hij) (unitInterval.nonneg _) (unitInterval.le_one _) fun j ↦ by
        rw [infoDensityReal_coe, ← mem_activeSet_iff]; exact hF (Finset.orderEmbOfFin_mem F hcard j)
  have hncard := Set.ncard_le_ncard (s := Set.range d)
    (t := {x : ℝ | iteratedDeriv 2 (infoDensityReal n (optimalOutput n)) x = 0} ∩ Set.Ioo 0 1)
    (by rintro _ ⟨s, rfl⟩; exact ⟨hd_zero s, lt_of_le_of_lt (unitInterval.nonneg _) (hd_mem s).1,
      lt_of_lt_of_le (hd_mem s).2 (unitInterval.le_one _)⟩)
    (finite_zeros_iteratedDeriv_two_infoDensityReal hn)
  rw [Set.ncard_range_of_injective hd_mono.injective, Nat.card_eq_fintype_card,
    Fintype.card_fin, ← zeroCount_def] at hncard; omega
/-- For `n ≥ 1`, the KKT active set `activeSet n` is finite. -/
theorem finite_activeSet {n : ℕ} (hn : 1 ≤ n) : (activeSet n).Finite := by
  by_contra hinf; obtain ⟨F, hFsub, _⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 3)
  have := card_subset_activeSet_le hn hFsub
  have := zeroCount_iteratedDeriv_two_infoDensityReal_le hn; omega
/-- Sharp zero-counting bound `|(activeSet n)| ≤ 2 + ⌊N((0, 1); i'') / 2⌋` for `n ≥ 1`. -/
theorem activeSet_ncard_le_two_add_half_zeroCount {n : ℕ} (hn : 1 ≤ n) : (activeSet n).ncard ≤ 2 +
    zeroCount (Set.Ioo 0 1) (iteratedDeriv 2 (infoDensityReal n (optimalOutput n))) / 2 := by
  rw [Set.ncard_eq_toFinset_card _ (finite_activeSet hn)]
  exact card_subset_activeSet_le hn (by simp)
/-- **Proposition 7**: for `n ≥ 1`, `|𝒜_n| ≤ n + 1`. -/
theorem activeSet_ncard_le {n : ℕ} (hn : 1 ≤ n) : (activeSet n).ncard ≤ n + 1 := by
  have := activeSet_ncard_le_two_add_half_zeroCount hn
  have := zeroCount_iteratedDeriv_two_infoDensityReal_le hn; omega
/-- Every CAID for `n ≥ 1` has finite support (discreteness of all CAIDs). -/
theorem IsCAID.finite_support {n : ℕ} (hn : 1 ≤ n) {μ : Measure I} (hμ : IsCAID n μ) :
    μ.support.Finite := (finite_activeSet hn).subset (support_subset_activeSet_of_isCAID hμ)
/-- **Theorem 6**. -/
theorem IsCAID.support_ncard_le_two_add_half_zeroCount {n : ℕ} (hn : 1 ≤ n) {μ : Measure I}
    (hμ : IsCAID n μ) : μ.support.ncard ≤ 2 +
      zeroCount (Set.Ioo 0 1) (iteratedDeriv 2 (infoDensityReal n (optimalOutput n))) / 2 :=
  (Set.ncard_le_ncard (support_subset_activeSet_of_isCAID hμ) (finite_activeSet hn)).trans
    (activeSet_ncard_le_two_add_half_zeroCount hn)
/-- **Theorem 6**. -/
theorem IsCAID.support_ncard_le_two_add_half {n : ℕ} (hn : 1 ≤ n) {μ : Measure I}
    (hμ : IsCAID n μ) : μ.support.ncard ≤ 2 + n / 2 := by
  have := hμ.support_ncard_le_two_add_half_zeroCount hn
  have := zeroCount_iteratedDeriv_two_infoDensityReal_le hn; omega

/-! ### 2. Atomic expansion of finite-support input measures -/
/-- Any measure on `unitInterval` whose support lies in `s` equals `∑ x ∈ s, μ {x} • dirac x`. -/
theorem eq_sum_dirac_of_support_subset {μ : Measure I} {s : Finset I}
    (hs : μ.support ⊆ (s : Set I)) : μ = ∑ x ∈ s, μ {x} • Measure.dirac x := by
  have hcompl : μ (s : Set I)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hs) (ae_iff.mp Measure.support_mem_ae)
  ext A hA; rw [sum_apply]
  have hsub : A ⊆ (A ∩ (s : Set I)) ∪ (s : Set I)ᶜ := fun z hz ↦
    if hzs : z ∈ (s : Set I) then Or.inl ⟨hz, hzs⟩ else Or.inr hzs
  have hsplit : μ A = μ (A ∩ (s : Set I)) := le_antisymm
    ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hcompl, add_zero])))
    (measure_mono Set.inter_subset_left)
  have hunion : A ∩ (s : Set I) = ⋃ x ∈ s, A ∩ ({x} : Set I) := by
    ext z; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨z, h2, h1, rfl⟩, fun ⟨x, hx, h1, hzx⟩ ↦ ⟨hzx ▸ h1, hzx ▸ hx⟩⟩
  rw [hsplit, hunion, measure_biUnion_finset (fun _ _ _ _ hxy ↦ Disjoint.mono
    Set.inter_subset_right Set.inter_subset_right (Set.disjoint_singleton.mpr hxy))
    (fun x _ ↦ hA.inter (measurableSet_singleton x))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]; by_cases hxA : x ∈ A
  · rw [Set.indicator_of_mem hxA, Pi.one_apply, mul_one,
      Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hxA)]
  · have hdisj : A ∩ ({x} : Set I) = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦ hxA (hz.2 ▸ hz.1)
    rw [Set.indicator_of_notMem hxA, mul_zero, hdisj, measure_empty]
/-- Atomic expansion of any measure `μ` on `unitInterval` with finite support. -/
theorem eq_sum_dirac_of_finite_support {μ : Measure I} (hfin : μ.support.Finite) :
    μ = ∑ x ∈ hfin.toFinset, μ {x} • Measure.dirac x := eq_sum_dirac_of_support_subset (by simp)
/-- Atomic expansion of any CAID `μ` for `n ≥ 1`. -/
theorem IsCAID.eq_sum_dirac {n : ℕ} (hn : 1 ≤ n) {μ : Measure I} (hμ : IsCAID n μ) :
    μ = ∑ x ∈ (hμ.finite_support hn).toFinset, μ {x} • Measure.dirac x :=
  eq_sum_dirac_of_finite_support (hμ.finite_support hn)
private lemma integral_of_support_subset {μ : Measure I} [IsFiniteMeasure μ]
    {s : Finset I} (hs : μ.support ⊆ (s : Set I)) (f : I → ℝ) :
    ∫ x, f x ∂μ = ∑ x ∈ s, μ.real {x} * f x := by
  conv_lhs => rw [eq_sum_dirac_of_support_subset hs]
  rw [integral_finsetSum_measure fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)]; simp [Measure.real]
private lemma sum_measureReal_of_support_subset {μ : Measure I} [IsProbabilityMeasure μ]
    {s : Finset I} (hs : μ.support ⊆ (s : Set I)) : ∑ x ∈ s, μ.real {x} = 1 := by
  simpa [Measure.real] using (integral_of_support_subset hs (fun _ ↦ (1 : ℝ))).symm
private lemma binomialOutput_real_of_support_subset {n : ℕ} {μ : Measure I}
    [IsFiniteMeasure μ] {s : Finset I} (hs : μ.support ⊆ (s : Set I)) (y : ℕ) :
    (binomialOutput n μ).real {y} = ∑ x ∈ s, μ.real {x} * (binomialKernel n x).real {y} := by
  rw [binomialOutput_real_singleton, integral_of_support_subset hs]
  simp_rw [← binomialKernel_real_singleton]
private lemma mem_support_iff_measure_ne_zero {μ : Measure I}
    (hfin : μ.support.Finite) {x : I} : x ∈ μ.support ↔ μ {x} ≠ 0 := by
  refine ⟨fun hx h0 ↦ ?_, fun hne ↦ by_contra fun hx_not ↦ hne
    (measure_mono_null (Set.singleton_subset_iff.mpr hx_not) (ae_iff.mp Measure.support_mem_ae))⟩
  let F : Finset I := hfin.toFinset.erase x
  have hclosed : IsClosed (F : Set I) := F.finite_toSet.isClosed
  have hF_compl : μ (F : Set I)ᶜ = 0 := by
    rw [eq_sum_dirac_of_finite_support hfin, sum_apply]; refine Finset.sum_eq_zero fun z hz ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hclosed.isOpen_compl.measurableSet]
    rcases eq_or_ne z x with rfl | hzx
    · simp [h0]
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Finset.mem_coe.mpr
        (Finset.mem_erase.mpr ⟨hzx, hz⟩))), mul_zero]
  exact (Finset.mem_erase.mp (Finset.mem_coe.mp
    (Measure.support_subset_of_isClosed hclosed (ae_iff.mpr hF_compl) hx))).1 rfl
private lemma mem_support_iff_measureReal_pos {μ : Measure I} [IsFiniteMeasure μ]
    (hfin : μ.support.Finite) {x : I} : x ∈ μ.support ↔ 0 < μ.real {x} := by
  rw [mem_support_iff_measure_ne_zero hfin]
  exact ⟨fun h ↦ ENNReal.toReal_pos h (measure_ne_top μ _),
    fun h h0 ↦ h.ne' (by simp [Measure.real, h0])⟩

/-! ### 3. Section VI-B: Full rank of kernel matrix, strict concavity, and CAID uniqueness -/
/-- The `(n + 1) × (n + 1)` binomial channel transition matrix `A_{i, k} = P_{Y | X}(i | x_k)`. -/
noncomputable def binomialKernelMatrix (n : ℕ) (x : Fin (n + 1) → I) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i k ↦ (binomialKernel n (x k)).real {i.1}
theorem binomialKernelMatrix_def (n : ℕ) (x : Fin (n + 1) → I) :
    binomialKernelMatrix n x = Matrix.of fun i k ↦ (binomialKernel n (x k)).real {i.1} := by rfl
@[simp, grind =] theorem binomialKernelMatrix_apply (n : ℕ) (x : Fin (n + 1) → I)
    (i k : Fin (n + 1)) :
    binomialKernelMatrix n x i k = (binomialKernel n (x k)).real {i.1} := by rfl
private lemma natDegree_bernsteinPolynomial_le {n k : ℕ} (hk : k ≤ n) :
    (bernsteinPolynomial ℝ n k).natDegree ≤ n := by
  rw [bernsteinPolynomial]
  have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hleft : ((n.choose k : ℝ[X]) * X ^ k).natDegree ≤ k := by
    rw [← C_eq_natCast]; exact natDegree_C_mul_X_pow_le _ k
  have hright : ((1 - X : ℝ[X]) ^ (n - k)).natDegree ≤ n - k :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (n - k) h1X)
  exact natDegree_mul_le.trans ((add_le_add hleft hright).trans (by omega))
private lemma transpose_mulVec_binomialKernelMatrix_injective {n : ℕ} {x : Fin (n + 1) → I}
    (hx : Function.Injective x) : Function.Injective (binomialKernelMatrix n x)ᵀ.mulVec := by
  intro c₁ c₂ heq; let c : Fin (n + 1) → ℝ := fun i ↦ c₁ i - c₂ i
  let P : ℝ[X] := ∑ i : Fin (n + 1), C (c i) * bernsteinPolynomial ℝ n i.1
  have hdeg : P.natDegree < Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]; refine Nat.lt_succ_of_le
      (natDegree_sum_le_of_forall_le _ _ fun i _ ↦ natDegree_mul_le.trans ?_)
    rw [natDegree_C, zero_add]; exact natDegree_bernsteinPolynomial_le (Nat.lt_succ_iff.mp i.2)
  have heval (k : Fin (n + 1)) : P.eval (x k : ℝ) = 0 := by
    have hck := congrFun heq k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, binomialKernelMatrix_apply,
      binomialKernel_real_singleton] at hck
    have hsub : ∑ i : Fin (n + 1), c i *
        ((n.choose i.1 : ℝ) * (x k : ℝ) ^ i.1 * (1 - (x k : ℝ)) ^ (n - i.1)) = 0 := by
      simp only [c, sub_mul, Finset.sum_sub_distrib]
      linarith [show ∑ i : Fin (n + 1), c₁ i * ((n.choose i.1 : ℝ) * (x k : ℝ) ^ i.1 *
          (1 - (x k : ℝ)) ^ (n - i.1)) = ∑ i : Fin (n + 1), ((n.choose i.1 : ℝ) * (x k : ℝ) ^ i.1 *
          (1 - (x k : ℝ)) ^ (n - i.1)) * c₁ i from Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
        show ∑ i : Fin (n + 1), c₂ i * ((n.choose i.1 : ℝ) * (x k : ℝ) ^ i.1 *
          (1 - (x k : ℝ)) ^ (n - i.1)) = ∑ i : Fin (n + 1), ((n.choose i.1 : ℝ) * (x k : ℝ) ^ i.1 *
          (1 - (x k : ℝ)) ^ (n - i.1)) * c₂ i from Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    rw [show P = ∑ i : Fin (n + 1), C (c i) * bernsteinPolynomial ℝ n i.1 from rfl,
      ← coe_evalRingHom, map_sum]; simpa [bernsteinPolynomial, mul_assoc] using hsub
  have hP0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (fun j k hjk ↦ hx (Subtype.ext hjk)) heval hdeg
  have hc0 : ∀ m : ℕ, (hm : m < n + 1) → c ⟨m, hm⟩ = 0 := fun m ↦
    Nat.strong_induction_on m fun m ih hm ↦ by
      have hd0 : (Polynomial.derivative^[m] P).eval 0 = 0 := by rw [hP0]; simp
      rw [show P = ∑ i : Fin (n + 1), C (c i) * bernsteinPolynomial ℝ n i.1 from rfl,
        Polynomial.iterate_derivative_sum, ← coe_evalRingHom, map_sum,
        Finset.sum_eq_single (⟨m, hm⟩ : Fin (n + 1))] at hd0
      · simp only [coe_evalRingHom, Polynomial.iterate_derivative_C_mul, eval_mul, eval_C] at hd0
        exact (mul_eq_zero.mp hd0).resolve_right
          (bernsteinPolynomial.iterate_derivative_at_0_ne_zero ℝ n m (by omega))
      · intro i _ him
        simp only [coe_evalRingHom, Polynomial.iterate_derivative_C_mul, eval_mul, eval_C]
        rcases lt_trichotomy i.1 m with hlt | heq' | hgt
        · rw [ih i.1 hlt i.2, zero_mul]
        · exact False.elim (him (Fin.ext heq'))
        · rw [bernsteinPolynomial.iterate_derivative_at_0_eq_zero_of_lt ℝ n hgt, mul_zero]
      · simp
  ext i; exact sub_eq_zero.mp (hc0 i.1 i.2)
/-- `binomialKernelMatrix n x` has unit determinant whenever `x` is injective. -/
theorem isUnit_det_binomialKernelMatrix {n : ℕ} {x : Fin (n + 1) → I}
    (hx : Function.Injective x) : IsUnit (binomialKernelMatrix n x).det := by
  have hunitT : IsUnit (binomialKernelMatrix n x)ᵀ :=
    Matrix.mulVec_injective_iff_isUnit.mp (transpose_mulVec_binomialKernelMatrix_injective hx)
  rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose] at hunitT
/-- Nonvanishing determinant of `binomialKernelMatrix n x` for injective `x`. -/
theorem det_binomialKernelMatrix_ne_zero {n : ℕ} {x : Fin (n + 1) → I}
    (hx : Function.Injective x) : (binomialKernelMatrix n x).det ≠ 0 :=
  (isUnit_det_binomialKernelMatrix hx).ne_zero
/-- **Proposition 8**: `binomialKernelMatrix n x` has full rank `n + 1`
for any injective (in particular, strictly increasing) tuple `x`. -/
theorem rank_binomialKernelMatrix {n : ℕ} {x : Fin (n + 1) → I}
    (hx : Function.Injective x) : (binomialKernelMatrix n x).rank = n + 1 := by
  simpa using Matrix.rank_of_isUnit (binomialKernelMatrix n x)
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_binomialKernelMatrix hx))
/-- Specialization of Proposition 8 to `StrictMono x`. -/
theorem rank_binomialKernelMatrix_of_strictMono {n : ℕ} {x : Fin (n + 1) → I}
    (hx : StrictMono x) : (binomialKernelMatrix n x).rank = n + 1 :=
  rank_binomialKernelMatrix hx.injective
/-- Injectivity of `p_X ↦ A p_X` (`Eq. (153)`). -/
theorem mulVec_binomialKernelMatrix_injective {n : ℕ} {x : Fin (n + 1) → I}
    (hx : Function.Injective x) : Function.Injective (binomialKernelMatrix n x).mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_binomialKernelMatrix hx))
/-- Linear system representation `A p_X = p_Y`. -/
theorem mulVec_binomialKernelMatrix_measureReal {n : ℕ} {x : Fin (n + 1) → I}
    (hx : Function.Injective x) {μ : Measure I} [IsFiniteMeasure μ]
    (hsupp : μ.support ⊆ Set.range x) :
    (binomialKernelMatrix n x).mulVec (fun k ↦ μ.real {x k}) =
      fun i : Fin (n + 1) ↦ (binomialOutput n μ).real {i.1} := by
  classical
  have hs : μ.support ⊆ ((Finset.univ.image x : Finset I) : Set I) := by simpa using hsupp
  ext i; simp only [Matrix.mulVec, dotProduct, binomialKernelMatrix_apply]
  rw [binomialOutput_real_of_support_subset hs, Finset.sum_image fun _ _ _ _ h ↦ hx h]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private instance instInfiniteUnitInterval : Infinite I :=
  Infinite.of_injective (fun m : ℕ ↦ (⟨1 / ((m : ℝ) + 2), ⟨by positivity,
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)⟩⟩ : I))
    fun a b hab ↦ by
      have h := congrArg Subtype.val hab; dsimp only at h
      have h' : (a : ℝ) + 2 = (b : ℝ) + 2 := by
        field_simp [show ((a : ℝ) + 2) ≠ 0 by positivity,
          show ((b : ℝ) + 2) ≠ 0 by positivity] at h; linarith
      exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))
/-- Output injectivity over finite measures supported on `X ⊆ unitInterval` with `|X| ≤ n + 1`. -/
theorem binomialOutput_injective_on_ncard_le {n : ℕ} {X : Set I} (hX : X.Finite)
    (hcard : X.ncard ≤ n + 1) {μ₁ μ₂ : Measure I} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h₁ : μ₁.support ⊆ X) (h₂ : μ₂.support ⊆ X) (hout : binomialOutput n μ₁ = binomialOutput n μ₂) :
    μ₁ = μ₂ := by
  classical
  obtain ⟨F, hFsub, hFcard⟩ := Infinite.exists_superset_card_eq hX.toFinset (n + 1)
    (by simpa [Set.ncard_eq_toFinset_card _ hX] using hcard)
  let x : Fin (n + 1) → I := F.orderEmbOfFin hFcard
  have hx_inj : Function.Injective x := (F.orderEmbOfFin hFcard).injective
  have hXF : X ⊆ (F : Set I) := fun z hz ↦ Finset.mem_coe.mpr (hFsub (hX.mem_toFinset.mpr hz))
  have hXrange : X ⊆ Set.range x := by rwa [Finset.range_orderEmbOfFin F hFcard]
  have hp : (fun k ↦ μ₁.real {x k}) = fun k ↦ μ₂.real {x k} :=
    mulVec_binomialKernelMatrix_injective hx_inj <| by
      rw [mulVec_binomialKernelMatrix_measureReal hx_inj (h₁.trans hXrange),
        mulVec_binomialKernelMatrix_measureReal hx_inj (h₂.trans hXrange), hout]
  rw [eq_sum_dirac_of_support_subset (h₁.trans hXF), eq_sum_dirac_of_support_subset (h₂.trans hXF)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  obtain ⟨k, rfl⟩ : z ∈ Set.range x := by rwa [Finset.range_orderEmbOfFin F hFcard]
  rw [measure_eq_of_measureReal_eq (congrFun hp k)]
private lemma klDiv_binomialOutput_smul_add_ne_top (n : ℕ) (μ₁ μ₂ : Measure I)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {a b : ℝ≥0} (ha : a ≠ 0) (hab : a + b = 1) :
    klDiv (binomialOutput n μ₁)
      (binomialOutput n ((a : ℝ≥0∞) • μ₁ + (b : ℝ≥0∞) • μ₂)) ≠ ⊤ := by
  let _ : IsProbabilityMeasure ((a : ℝ≥0∞) • μ₁ + (b : ℝ≥0∞) • μ₂) :=
    ⟨by simp [← ENNReal.coe_add, hab]⟩
  have htop := binomialMutualInfoENNReal_ne_top n ((a : ℝ≥0∞) • μ₁ + (b : ℝ≥0∞) • μ₂)
  rw [binomialMutualInfoENNReal_def,
    channelMutualInfo_smul_add_smul_eq μ₁ μ₂ (binomialKernel n) hab,
    ← binomialOutput_def, ← binomialOutput_def] at htop
  have hmul := ne_top_of_le_ne_top htop le_self_add
  exact ne_top_of_le_ne_top (fun h ↦ hmul (by rw [h, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha)]))
    le_add_self
/-- Two-point mixture decomposition of `binomialMutualInfo`.
-/
theorem binomialMutualInfo_mixture_sub (n : ℕ) (μ₁ μ₂ : Measure I)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    binomialMutualInfo n (ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂) -
      (1 - t) * binomialMutualInfo n μ₁ - t * binomialMutualInfo n μ₂ =
      (1 - t) * (klDiv (binomialOutput n μ₁)
        (binomialOutput n (ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂))).toReal +
      t * (klDiv (binomialOutput n μ₂)
        (binomialOutput n (ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂))).toReal := by
  let a : ℝ≥0 := Real.toNNReal (1 - t); let b : ℝ≥0 := Real.toNNReal t
  have ha0 : 0 < 1 - t := sub_pos.mpr ht.2
  have hab : a + b = 1 := by
    ext; simp [a, b, Real.coe_toNNReal _ ha0.le, Real.coe_toNNReal _ ht.1.le]
  let μt := (a : ℝ≥0∞) • μ₁ + (b : ℝ≥0∞) • μ₂
  let _ : IsProbabilityMeasure μt := ⟨by simp [μt, ← ENNReal.coe_add, hab]⟩
  have hmix := channelMutualInfo_smul_add_smul_eq μ₁ μ₂ (binomialKernel n) hab
  rw [show (a : ℝ≥0∞) • μ₁ + (b : ℝ≥0∞) • μ₂ = μt from rfl, ← binomialMutualInfoENNReal_def,
    ← binomialMutualInfoENNReal_def, ← binomialMutualInfoENNReal_def, ← binomialOutput_def,
    ← binomialOutput_def, ← binomialOutput_def] at hmix
  have htop := hmix ▸ binomialMutualInfoENNReal_ne_top n μt
  have hreal := congrArg ENNReal.toReal hmix
  have hs1 := klDiv_binomialOutput_smul_add_ne_top n μ₁ μ₂ (Real.toNNReal_pos.mpr ha0).ne' hab
  have hs2 : klDiv (binomialOutput n μ₂) (binomialOutput n μt) ≠ ⊤ := by
    dsimp only [μt]; rw [add_comm ((a : ℝ≥0∞) • μ₁)]
    exact klDiv_binomialOutput_smul_add_ne_top n μ₂ μ₁ (Real.toNNReal_pos.mpr ht.1).ne'
      (add_comm a b ▸ hab)
  rw [← binomialMutualInfo_def, ENNReal.toReal_add (ne_top_of_le_ne_top htop le_self_add)
      (ne_top_of_le_ne_top htop le_add_self), ENNReal.toReal_mul, ENNReal.toReal_mul,
    (ENNReal.coe_toReal a).trans (Real.coe_toNNReal _ ha0.le),
    (ENNReal.coe_toReal b).trans (Real.coe_toNNReal _ ht.1.le),
    ENNReal.toReal_add (binomialMutualInfoENNReal_ne_top n μ₁) hs1,
    ENNReal.toReal_add (binomialMutualInfoENNReal_ne_top n μ₂) hs2,
    ← binomialMutualInfo_def, ← binomialMutualInfo_def] at hreal
  have hgoal : binomialMutualInfo n μt - (1 - t) * binomialMutualInfo n μ₁ -
      t * binomialMutualInfo n μ₂ =
      (1 - t) * (klDiv (binomialOutput n μ₁) (binomialOutput n μt)).toReal +
      t * (klDiv (binomialOutput n μ₂) (binomialOutput n μt)).toReal := by
    dsimp only [μt, a, b] at hreal ⊢; linarith
  exact hgoal
/-- Strict concavity of `binomialMutualInfo n` over probability measures supported on any finite
subset `X ⊆ unitInterval` of cardinality at most `n + 1`. -/
theorem strictConcaveOn_binomialMutualInfo_of_ncard_le {n : ℕ} {X : Set I} (hX : X.Finite)
    (hcard : X.ncard ≤ n + 1) {μ₁ μ₂ : Measure I} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (h₁ : μ₁.support ⊆ X) (h₂ : μ₂.support ⊆ X) (hne : μ₁ ≠ μ₂)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (1 - t) * binomialMutualInfo n μ₁ + t * binomialMutualInfo n μ₂ <
      binomialMutualInfo n (ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂) := by
  let a : ℝ≥0 := Real.toNNReal (1 - t); let b : ℝ≥0 := Real.toNNReal t
  have ha0 : 0 < 1 - t := sub_pos.mpr ht.2
  have hab : a + b = 1 := by
    ext; simp [a, b, Real.coe_toNNReal _ ha0.le, Real.coe_toNNReal _ ht.1.le]
  let μt := ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂
  let _ : IsProbabilityMeasure μt := ⟨by
    change ((a : ℝ≥0∞) • μ₁ + (b : ℝ≥0∞) • μ₂) Set.univ = 1; simp [← ENNReal.coe_add, hab]⟩
  have h1t_ne : binomialOutput n μ₁ ≠ binomialOutput n μt := fun heq ↦
    hne (binomialOutput_injective_on_ncard_le hX hcard h₁ h₂ (Measure.ext_of_singleton fun y ↦ by
      have h := congrArg (fun ν : Measure ℕ ↦ ν.real {y}) heq
      have hνt : (binomialOutput n μt).real {y} =
          (1 - t) * (binomialOutput n μ₁).real {y} + t * (binomialOutput n μ₂).real {y} := by
        rw [show binomialOutput n μt = ENNReal.ofReal (1 - t) • binomialOutput n μ₁ +
            ENNReal.ofReal t • binomialOutput n μ₂ by
              simp [μt, binomialOutput_add, binomialOutput_smul],
          Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0.le,
          ENNReal.toReal_ofReal ht.1.le, ← Measure.real, ← Measure.real]
      rw [hνt] at h; exact measure_eq_of_measureReal_eq (by nlinarith [ht.1])))
  have hpos1 : 0 < (1 - t) * (klDiv (binomialOutput n μ₁) (binomialOutput n μt)).toReal :=
    mul_pos ha0 (ENNReal.toReal_pos (fun h0 ↦ h1t_ne (klDiv_eq_zero_iff.mp h0))
      (klDiv_binomialOutput_smul_add_ne_top n μ₁ μ₂ (Real.toNNReal_pos.mpr ha0).ne' hab))
  have hnn2 : 0 ≤ t * (klDiv (binomialOutput n μ₂) (binomialOutput n μt)).toReal :=
    mul_nonneg ht.1.le ENNReal.toReal_nonneg
  have hsub := binomialMutualInfo_mixture_sub n μ₁ μ₂ ht
  change binomialMutualInfo n μt - _ - _ = _ at hsub; change _ < binomialMutualInfo n μt; linarith
/-- **Theorem**: if `X ⊆ [0, 1]` has cardinality `n + 1`, then
`μ ↦ binomialMutualInfo n μ` is strictly concave over probability measures supported on `X`. -/
theorem strictConcaveOn_binomialMutualInfo_of_ncard_eq {n : ℕ} {X : Set I}
    (hcard : X.ncard = n + 1) {μ₁ μ₂ : Measure I} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (h₁ : μ₁.support ⊆ X) (h₂ : μ₂.support ⊆ X) (hne : μ₁ ≠ μ₂)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (1 - t) * binomialMutualInfo n μ₁ + t * binomialMutualInfo n μ₂ <
      binomialMutualInfo n (ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂) :=
  strictConcaveOn_binomialMutualInfo_of_ncard_le
    (Set.finite_of_ncard_ne_zero (by omega)) hcard.le h₁ h₂ hne ht
/-- **Corollary (lines 1464–1466, part 1)**: strict concavity over `activeSet n` (`n ≥ 1`). -/
theorem strictConcave_binomialMutualInfo_activeSet {n : ℕ} (hn : 1 ≤ n) {μ₁ μ₂ : Measure I}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h₁ : μ₁.support ⊆ activeSet n)
    (h₂ : μ₂.support ⊆ activeSet n) (hne : μ₁ ≠ μ₂) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (1 - t) * binomialMutualInfo n μ₁ + t * binomialMutualInfo n μ₂ <
      binomialMutualInfo n (ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂) :=
  strictConcaveOn_binomialMutualInfo_of_ncard_le (finite_activeSet hn) (activeSet_ncard_le hn)
    h₁ h₂ hne ht
/-- Uniqueness of CAIDs for `n ≥ 1`: any two CAIDs coincide. -/
theorem eq_of_isCAID {n : ℕ} (hn : 1 ≤ n) {μ₁ μ₂ : Measure I} (h₁ : IsCAID n μ₁)
    (h₂ : IsCAID n μ₂) : μ₁ = μ₂ := by
  let _ := ((isCAID_def n μ₁).mp h₁).1; let _ := ((isCAID_def n μ₂).mp h₂).1
  exact binomialOutput_injective_on_ncard_le (finite_activeSet hn) (activeSet_ncard_le hn)
    (support_subset_activeSet_of_isCAID h₁) (support_subset_activeSet_of_isCAID h₂)
    ((binomialOutput_eq_optimalOutput_of_isCAID h₁).trans
      (binomialOutput_eq_optimalOutput_of_isCAID h₂).symm)
/-- **Corollary (lines 1464–1466, part 2)**: for `n ≥ 1`, there exists a unique CAID $P_{X^\star}$.
-/
theorem existsUnique_isCAID {n : ℕ} (hn : 1 ≤ n) : ∃! μ : Measure I, IsCAID n μ :=
  let ⟨μ, hμ⟩ := exists_isCAID n; ⟨μ, hμ, fun _ hν ↦ eq_of_isCAID hn hν hμ⟩
/-- Canonical capacity-achieving input distribution $P_{X^\star}$ on `unitInterval`. -/
noncomputable def optimalInput (n : ℕ) : Measure I := Classical.choose (exists_isCAID n)
theorem optimalInput_def (n : ℕ) : optimalInput n = Classical.choose (exists_isCAID n) := by rfl
/-- `optimalInput n` is a CAID for every `n : ℕ`. -/
theorem isCAID_optimalInput (n : ℕ) : IsCAID n (optimalInput n) :=
  Classical.choose_spec (exists_isCAID n)
/-- `optimalInput n` is a probability measure on `unitInterval`. -/
scoped instance instIsProbabilityMeasureOptimalInput (n : ℕ) :
    IsProbabilityMeasure (optimalInput n) :=
  ((isCAID_def n _).mp (isCAID_optimalInput n)).1
@[simp, grind =] theorem binomialOutput_optimalInput (n : ℕ) :
    binomialOutput n (optimalInput n) = optimalOutput n :=
  binomialOutput_eq_optimalOutput_of_isCAID (isCAID_optimalInput n)
/-- For `n ≥ 1`, every CAID equals `optimalInput n`. -/
theorem eq_optimalInput_of_isCAID {n : ℕ} (hn : 1 ≤ n) {μ : Measure I} (hμ : IsCAID n μ) :
    μ = optimalInput n := eq_of_isCAID hn hμ (isCAID_optimalInput n)
/-- For `n ≥ 1`, `optimalInput n` has finite support. -/
theorem finite_support_optimalInput {n : ℕ} (hn : 1 ≤ n) : (optimalInput n).support.Finite :=
  (isCAID_optimalInput n).finite_support hn

/-! ### 4. Section VI-C: Reflection symmetry of CAIDs and optimal output -/
private lemma isProbabilityMeasure_map_symm (μ : Measure I) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map unitInterval.symm) :=
  ⟨by rw [Measure.map_apply unitInterval.continuous_symm.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩
private lemma sum_Iic_rev (n : ℕ) (f : ℕ → ℝ) :
    ∑ y ∈ Finset.Iic n, f (n - y) = ∑ y ∈ Finset.Iic n, f y :=
  Finset.sum_nbij (fun y ↦ n - y) (fun y _ ↦ Finset.mem_Iic.mpr (Nat.sub_le n y))
    (fun _ hy₁ _ hy₂ h ↦ by
      dsimp only at h; have := Finset.mem_Iic.mp hy₁; have := Finset.mem_Iic.mp hy₂; omega)
    (fun z hz ↦ ⟨n - z, Finset.mem_Iic.mpr (Nat.sub_le n z),
      Nat.sub_sub_self (Finset.mem_Iic.mp hz)⟩) fun _ _ ↦ rfl
/-- Reflecting an input probability measure via `x ↦ 1 - x` preserves `binomialMutualInfo n`. -/
theorem binomialMutualInfo_map_symm (n : ℕ) (μ : Measure I) [IsProbabilityMeasure μ] :
    binomialMutualInfo n (μ.map unitInterval.symm) = binomialMutualInfo n μ := by
  let _ := isProbabilityMeasure_map_symm μ
  rw [binomialMutualInfo_eq_entropy_sub, binomialMutualInfo_eq_entropy_sub]
  have hkern (x : I) {y : ℕ} (hy : y ≤ n) :
      (binomialKernel n (unitInterval.symm x)).real {y} = (binomialKernel n x).real {n - y} := by
    simpa using binomialKernel_real_singleton_symm (unitInterval.symm x) hy
  have hout {y : ℕ} (hy : y ≤ n) :
      (binomialOutput n (μ.map unitInterval.symm)).real {y} =
        (binomialOutput n μ).real {n - y} := by
    simp_rw [binomialOutput_real_singleton, ← binomialKernel_real_singleton]
    have hcont : Continuous fun x : I ↦ (binomialKernel n x).real {y} := by
      simp_rw [binomialKernel_real_singleton]; fun_prop
    rw [integral_map unitInterval.continuous_symm.aemeasurable hcont.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ hkern x hy)
  have hsum1 : ∑ y ∈ Finset.Iic n, Real.negMulLog
      ((binomialOutput n (μ.map unitInterval.symm)).real {y}) =
      ∑ y ∈ Finset.Iic n, Real.negMulLog ((binomialOutput n μ).real {y}) := by
    rw [Finset.sum_congr rfl fun y hy ↦ by rw [hout (Finset.mem_Iic.mp hy)],
      sum_Iic_rev n fun y ↦ Real.negMulLog ((binomialOutput n μ).real {y})]
  have hcond : Continuous fun x : I ↦
      ∑ y ∈ Finset.Iic n, Real.negMulLog ((binomialKernel n x).real {y}) := by
    simp_rw [binomialKernel_real_singleton]; fun_prop
  rw [hsum1, integral_map unitInterval.continuous_symm.aemeasurable hcond.aestronglyMeasurable]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [Finset.sum_congr rfl fun y hy ↦ by rw [hkern x (Finset.mem_Iic.mp hy)],
    sum_Iic_rev n fun y ↦ Real.negMulLog ((binomialKernel n x).real {y})]
/-- Reflecting a CAID via `unitInterval.symm` yields a CAID. -/
theorem IsCAID.map_symm {n : ℕ} {μ : Measure I} (hμ : IsCAID n μ) :
    IsCAID n (μ.map unitInterval.symm) := by
  obtain ⟨_, hcap⟩ := (isCAID_def n μ).mp hμ
  exact (isCAID_def n _).mpr ⟨isProbabilityMeasure_map_symm μ,
    (binomialMutualInfo_map_symm n μ).trans hcap⟩
/-- **Proposition**: for `n ≥ 1`, every CAID satisfies
`μ.map unitInterval.symm = μ` (`X^\star =^d 1 - X^\star`). -/
theorem IsCAID.map_symm_eq {n : ℕ} (hn : 1 ≤ n) {μ : Measure I} (hμ : IsCAID n μ) :
    μ.map unitInterval.symm = μ := eq_of_isCAID hn hμ.map_symm hμ
/-- Reflection invariance of `optimalInput n` for `n ≥ 1`. -/
theorem optimalInput_map_symm {n : ℕ} (hn : 1 ≤ n) :
    (optimalInput n).map unitInterval.symm = optimalInput n :=
  (isCAID_optimalInput n).map_symm_eq hn
/-- Point-mass reflection symmetry `μ.real {1 - x} = μ.real {x}` for any CAID (`n ≥ 1`). -/
theorem IsCAID.measureReal_singleton_symm {n : ℕ} (hn : 1 ≤ n) {μ : Measure I} (hμ : IsCAID n μ)
    (x : I) : μ.real {unitInterval.symm x} = μ.real {x} := by
  have hpre : unitInterval.symm ⁻¹' ({unitInterval.symm x} : Set I) = {x} := by
    ext z; simp [unitInterval.symm_involutive.eq_iff]
  have hm := congrArg (fun ν : Measure I ↦ ν.real {unitInterval.symm x}) (hμ.map_symm_eq hn)
  rw [Measure.real, Measure.map_apply unitInterval.continuous_symm.measurable
    (measurableSet_singleton _), hpre, ← Measure.real] at hm
  exact hm.symm
/-- Symmetry of the support of a CAID under `x ↦ 1 - x` (`n ≥ 1`). -/
theorem IsCAID.symm_mem_support_iff {n : ℕ} (hn : 1 ≤ n) {μ : Measure I} (hμ : IsCAID n μ)
    {x : I} : unitInterval.symm x ∈ μ.support ↔ x ∈ μ.support := by
  let _ := ((isCAID_def n μ).mp hμ).1
  rw [mem_support_iff_measureReal_pos (hμ.finite_support hn),
    mem_support_iff_measureReal_pos (hμ.finite_support hn), hμ.measureReal_singleton_symm hn x]
/-- Output reflection symmetry `(optimalOutput n).real {n - y} = (optimalOutput n).real {y}` for
all `y ≤ n`. -/
theorem optimalOutput_real_singleton_sub {n y : ℕ} (hy : y ≤ n) :
    (optimalOutput n).real {n - y} = (optimalOutput n).real {y} := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl : y = 0 := by omega
    simp
  · rw [← binomialOutput_optimalInput]
    exact binomialOutput_real_singleton_sub_of_symm (optimalInput_map_symm (by omega)) hy

/-! ### 5. Section VI-D: Endpoint inclusion, boundary capacity formula, and support localization -/
private lemma double_sum_cov_identity {n : ℕ} {p g : ℕ → ℝ} {m : ℝ}
    (hp1 : ∑ y ∈ Finset.Iic n, p y = 1) (hpm : ∑ y ∈ Finset.Iic n, p y * (y : ℝ) = m) :
    2 * ∑ y ∈ Finset.Iic n, p y * ((y : ℝ) - m) * g y =
      ∑ y₁ ∈ Finset.Iic n, ∑ y₂ ∈ Finset.Iic n,
        p y₁ * p y₂ * ((y₁ : ℝ) - (y₂ : ℝ)) * (g y₁ - g y₂) := by
  set S := Finset.Iic n; let A := ∑ y ∈ S, p y * (y : ℝ) * g y; let B := ∑ y ∈ S, p y * g y
  have hLHS : ∑ y ∈ S, p y * ((y : ℝ) - m) * g y = A - m * B := by
    dsimp [A, B]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp (y₁ : ℕ) : ∑ y₂ ∈ S, p y₁ * p y₂ * ((y₁ : ℝ) - (y₂ : ℝ)) * (g y₁ - g y₂) =
      (p y₁ * (y₁ : ℝ) * g y₁) * (∑ y₂ ∈ S, p y₂) - (p y₁ * (y₁ : ℝ)) * B -
        (p y₁ * g y₁) * (∑ y₂ ∈ S, p y₂ * (y₂ : ℝ)) + p y₁ * A := by
    dsimp [A, B]; simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hLHS]; simp_rw [hexp, hp1, hpm]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]; simp_rw [← Finset.sum_mul]; dsimp [A, B]; rw [hp1, hpm]; ring
/-- **Proposition (`\label{prop:0_is_optimal}`, left endpoint)**: `0 ∈ supp(μ)` for `n ≥ 1`. -/
theorem IsCAID.zero_mem_support {n : ℕ} (hn : 1 ≤ n) {μ : Measure I} (hμ : IsCAID n μ) :
    (0 : I) ∈ μ.support := by
  by_contra h0; obtain ⟨_, hcap⟩ := (isCAID_def n μ).mp hμ
  have hfin := hμ.finite_support hn; let S := hfin.toFinset
  have hμ_sum : μ = ∑ x ∈ S, μ {x} • Measure.dirac x := eq_sum_dirac_of_finite_support hfin
  have hSne : S.Nonempty := by_contra fun hemp ↦ IsProbabilityMeasure.ne_zero μ <| by
    rwa [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hμ_sum
  let x₀ : I := S.min' hSne; have hx₀S : x₀ ∈ S := S.min'_mem hSne
  have hx₀_supp : x₀ ∈ μ.support := hfin.mem_toFinset.mp hx₀S
  have hx₀_pos : 0 < (x₀ : ℝ) := lt_of_le_of_ne (unitInterval.nonneg x₀) fun h ↦
    h0 ((show x₀ = 0 from Subtype.ext h.symm) ▸ hx₀_supp)
  have hx₀_lt1 : (x₀ : ℝ) < 1 := by
    have hx₀_le : x₀ ≤ unitInterval.symm x₀ :=
      S.min'_le _ (hfin.mem_toFinset.mpr ((hμ.symm_mem_support_iff hn).mpr hx₀_supp))
    have hx₀_le' : (x₀ : ℝ) ≤ (unitInterval.symm x₀ : ℝ) := hx₀_le
    rw [unitInterval.coe_symm_eq] at hx₀_le'; linarith
  have hx₀_Ioo : (x₀ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₀_pos, hx₀_lt1⟩
  have hS'_ne : (S.erase x₀).Nonempty := by_contra fun hemp ↦ by
    have hSeq : S = {x₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx₀S, fun z hz ↦ by_contra
      fun hzx ↦ hemp ⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩⟩
    have hm1 : μ {x₀} = 1 := by
      have hu := measure_univ (μ := μ); rwa [hμ_sum, hSeq, Finset.sum_singleton, smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one] at hu
    have hcap0 : binomialCapacity n = 0 := by
      rw [← hcap, hμ_sum, hSeq, Finset.sum_singleton, hm1, one_smul, binomialMutualInfo_dirac]
    linarith [log_two_le_binomialCapacity hn, Real.log_pos one_lt_two]
  have hderiv0 : deriv (infoDensityReal n (optimalOutput n)) (x₀ : ℝ) = 0 :=
    IsLocalMax.deriv_eq_zero (Eventually.of_forall fun z ↦ by
      rw [infoDensityReal_eq_capacity_of_mem_support hμ hx₀_supp, infoDensityReal_def]
      exact infoDensity_optimalOutput_le n _)
  let p : ℕ → ℝ := fun y ↦ (binomialKernel n x₀).real {y}
  let g : ℕ → ℝ := fun y ↦ Real.log (p y / (optimalOutput n).real {y})
  let r : ℕ → ℝ := fun y ↦ (optimalOutput n).real {y} / p y
  let f : I → ℕ → ℝ :=
    fun x y ↦ ((x : ℝ) / (x₀ : ℝ)) ^ y * ((1 - (x : ℝ)) / (1 - (x₀ : ℝ))) ^ (n - y)
  have hcov : ∑ y ∈ Finset.Iic n, p y * ((y : ℝ) - (n : ℝ) * (x₀ : ℝ)) * g y = 0 := by
    have hd := deriv_infoDensityReal_eq_cov (n := n) (ν := optimalOutput n)
      (fun _ hy ↦ optimalOutput_singleton_ne_zero hy) hx₀_Ioo
    rw [hderiv0, show (⟨(x₀ : ℝ), ⟨hx₀_Ioo.1.le, hx₀_Ioo.2.le⟩⟩ : I) = x₀ from Subtype.ext rfl]
      at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left
      (inv_ne_zero (mul_pos hx₀_pos (sub_pos.mpr hx₀_lt1)).ne')
  have hp_pos {y : ℕ} (hy : y ≤ n) : 0 < p y := by
    dsimp [p]; rw [binomialKernel_real_singleton]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hy)) (pow_pos hx₀_pos y))
      (pow_pos (sub_pos.mpr hx₀_lt1) (n - y))
  have hr_eq {y : ℕ} (hy : y ≤ n) : r y = ∑ x ∈ S, μ.real {x} * f x y := by
    dsimp [r, p, f]; rw [← binomialOutput_eq_optimalOutput_of_isCAID hμ,
      binomialOutput_real_of_support_subset (by simp [S] : μ.support ⊆ (S : Set I)), Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [binomialKernel_real_singleton, binomialKernel_real_singleton, div_pow, div_pow]
    field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hy).ne', pow_ne_zero y hx₀_pos.ne',
      pow_ne_zero (n - y) (sub_pos.mpr hx₀_lt1).ne']
  have hr_mono {y₁ y₂ : ℕ} (hy₁₂ : y₁ ≤ y₂) (hy₂ : y₂ ≤ n) : r y₁ ≤ r y₂ := by
    rw [hr_eq (hy₁₂.trans hy₂), hr_eq hy₂]; refine Finset.sum_le_sum fun x hx ↦ ?_
    rcases eq_or_ne x x₀ with rfl | hne
    · dsimp [f]; rw [div_self hx₀_pos.ne', div_self (sub_pos.mpr hx₀_lt1).ne']; simp
    · have hgt : (x₀ : ℝ) < (x : ℝ) :=
        lt_of_le_of_ne (S.min'_le x hx) (Subtype.ext_iff.not.mp hne.symm)
      have hu1 : 1 ≤ (x : ℝ) / (x₀ : ℝ) := (one_le_div hx₀_pos).mpr hgt.le
      have hv0 : 0 ≤ (1 - (x : ℝ)) / (1 - (x₀ : ℝ)) :=
        div_nonneg (unitInterval.one_sub_nonneg x) (sub_pos.mpr hx₀_lt1).le
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ hu1 hy₁₂)
        (pow_le_pow_of_le_one hv0 ((div_le_one (sub_pos.mpr hx₀_lt1)).mpr (by linarith)) (by omega))
        (pow_nonneg hv0 _) (pow_nonneg (zero_le_one.trans hu1) _)) measureReal_nonneg
  have hterm_lt {x : I} (hx : x ∈ S.erase x₀) : f x 0 < f x n := by
    have hgt : (x₀ : ℝ) < (x : ℝ) := lt_of_le_of_ne (S.min'_le x (Finset.mem_of_mem_erase hx))
      (Subtype.ext_iff.not.mp (Finset.ne_of_mem_erase hx).symm)
    have hv0 : 0 ≤ (1 - (x : ℝ)) / (1 - (x₀ : ℝ)) :=
      div_nonneg (unitInterval.one_sub_nonneg x) (sub_pos.mpr hx₀_lt1).le
    dsimp [f]; simp only [pow_zero, one_mul, Nat.sub_self, mul_one]
    exact lt_trans
      (pow_lt_one₀ hv0 ((div_lt_one (sub_pos.mpr hx₀_lt1)).mpr (by linarith)) (by omega))
      (one_lt_pow₀ ((one_lt_div hx₀_pos).mpr hgt) (by omega))
  have hr_lt : r 0 < r n := by
    rw [hr_eq (Nat.zero_le n), hr_eq le_rfl, ← Finset.add_sum_erase _ _ hx₀S,
      ← Finset.add_sum_erase _ _ hx₀S]; obtain ⟨x₁, hx₁⟩ := hS'_ne
    have hdiag : μ.real {x₀} * f x₀ 0 ≤ μ.real {x₀} * f x₀ n := by
      dsimp [f]; rw [div_self hx₀_pos.ne', div_self (sub_pos.mpr hx₀_lt1).ne']; simp
    exact add_lt_add_of_le_of_lt hdiag (Finset.sum_lt_sum
      (fun x hx ↦ mul_le_mul_of_nonneg_left (hterm_lt hx).le measureReal_nonneg)
      ⟨x₁, hx₁, mul_lt_mul_of_pos_left (hterm_lt hx₁) ((mem_support_iff_measureReal_pos hfin).mp
        (hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hx₁)))⟩)
  have hg_eq (y : ℕ) : g y = -Real.log (r y) := by
    dsimp [g, r]; rw [← inv_div ((optimalOutput n).real {y}) (p y), Real.log_inv]
  have hdbl := double_sum_cov_identity (p := p) (g := g) (m := (n : ℝ) * (x₀ : ℝ))
    (by simpa [p, binomialOutput_dirac] using sum_Iic_binomialOutput_real_singleton n (.dirac x₀))
    (by rw [← binomialExpectReal_id n (x₀ : ℝ), binomialExpectReal_def]
        exact Finset.sum_congr rfl fun y _ ↦ by dsimp [p]; rw [binomialKernel_real_singleton])
  rw [hcov, mul_zero] at hdbl
  have hterm_np (y₁ y₂ : ℕ) (hy₁ : y₁ ∈ Finset.Iic n) (hy₂ : y₂ ∈ Finset.Iic n) :
      p y₁ * p y₂ * ((y₁ : ℝ) - (y₂ : ℝ)) * (g y₁ - g y₂) ≤ 0 := by
    have hp12 :=
      mul_nonneg (hp_pos (Finset.mem_Iic.mp hy₁)).le (hp_pos (Finset.mem_Iic.mp hy₂)).le
    have hg_anti {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : g b ≤ g a := by
      rw [hg_eq, hg_eq, neg_le_neg_iff]
      exact Real.log_le_log
        (div_pos (optimalOutput_real_singleton_pos (hab.trans hb)) (hp_pos (hab.trans hb)))
        (hr_mono hab hb)
    rcases le_total y₁ y₂ with hle | hle
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hp12 (sub_nonpos.mpr (Nat.cast_le.mpr hle)))
        (sub_nonneg.mpr (hg_anti hle (Finset.mem_Iic.mp hy₂)))
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp12 (sub_nonneg.mpr (Nat.cast_le.mpr hle)))
        (sub_nonpos.mpr (hg_anti hle (Finset.mem_Iic.mp hy₁)))
  have h0n_neg : p 0 * p n * (((0 : ℕ) : ℝ) - (n : ℝ)) * (g 0 - g n) < 0 := by
    have hgn0 : g n < g 0 := by
      rw [hg_eq, hg_eq, neg_lt_neg_iff]
      exact Real.log_lt_log
        (div_pos (optimalOutput_real_singleton_pos (Nat.zero_le n)) (hp_pos (Nat.zero_le n)))
        hr_lt
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (hp_pos (Nat.zero_le n))
      (hp_pos le_rfl)) (sub_neg.mpr (Nat.cast_lt.mpr (Nat.pos_of_ne_zero (by omega)))))
      (sub_pos.mpr hgn0)
  have hsum_neg : ∑ y₁ ∈ Finset.Iic n, ∑ y₂ ∈ Finset.Iic n,
      p y₁ * p y₂ * ((y₁ : ℝ) - (y₂ : ℝ)) * (g y₁ - g y₂) < 0 :=
    (Finset.sum_lt_sum (fun y₁ hy₁ ↦ Finset.sum_nonpos fun y₂ hy₂ ↦ hterm_np y₁ y₂ hy₁ hy₂)
      ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n), (Finset.sum_lt_sum (fun y₂ hy₂ ↦ hterm_np 0 y₂
        (Finset.mem_Iic.mpr (Nat.zero_le n)) hy₂) ⟨n, Finset.mem_Iic.mpr le_rfl, h0n_neg⟩).trans_eq
        Finset.sum_const_zero⟩).trans_eq Finset.sum_const_zero
  linarith
/-- **Proposition (`\label{prop:0_is_optimal}`, right endpoint)**: `1 ∈ supp(μ)` for `n ≥ 1`. -/
theorem IsCAID.one_mem_support {n : ℕ} (hn : 1 ≤ n) {μ : Measure I} (hμ : IsCAID n μ) :
    (1 : I) ∈ μ.support :=
  (show unitInterval.symm (0 : I) = 1 by ext; simp) ▸
    (hμ.symm_mem_support_iff hn).mpr (hμ.zero_mem_support hn)
/-- **Proposition**: `{0, 1} ⊆ supp(μ)` for `n ≥ 1` and any CAID `μ`.
-/
theorem IsCAID.pair_zero_one_subset_support {n : ℕ} (hn : 1 ≤ n) {μ : Measure I} (hμ : IsCAID n μ) :
    ({0, 1} : Set I) ⊆ μ.support := by
  rintro x (rfl | rfl); exacts [hμ.zero_mem_support hn, hμ.one_mem_support hn]
/-- **Corollary (`\label{cor:rel_cap_probY}`, `y = 0`)**: `C(n) = log (1 / P_{Y^\star}(0))`. -/
theorem binomialCapacity_eq_log_inv_optimalOutput_zero {n : ℕ} (hn : 1 ≤ n) :
    binomialCapacity n = Real.log (1 / (optimalOutput n).real {0}) := by
  have h0 : (0 : I) ∈ activeSet n := support_subset_activeSet_of_isCAID
    (isCAID_optimalInput n) ((isCAID_optimalInput n).zero_mem_support hn)
  rw [← mem_activeSet_iff.mp h0,
    infoDensity_eq_sum 0 (fun _ hy ↦ optimalOutput_singleton_ne_zero hy), Finset.sum_eq_single 0]
  · rw [binomialKernel_real_singleton]; simp
  · intro y _ hy0; rw [binomialKernel_real_singleton]; simp [zero_pow hy0]
  · intro h; exact False.elim (h (Finset.mem_Iic.mpr (Nat.zero_le n)))
/-- **Corollary (`\label{cor:rel_cap_probY}`, `y = n`)**: `C(n) = log (1 / P_{Y^\star}(n))`. -/
theorem binomialCapacity_eq_log_inv_optimalOutput_self {n : ℕ} (hn : 1 ≤ n) :
    binomialCapacity n = Real.log (1 / (optimalOutput n).real {n}) := by
  rw [binomialCapacity_eq_log_inv_optimalOutput_zero hn,
    ← optimalOutput_real_singleton_sub (le_rfl : n ≤ n), Nat.sub_self]
/-- Exponential form `P_{Y^\star}(0) = exp (-C(n))` (`n ≥ 1`). -/
theorem optimalOutput_real_zero_eq_exp_neg {n : ℕ} (hn : 1 ≤ n) :
    (optimalOutput n).real {0} = Real.exp (-binomialCapacity n) := by
  rw [binomialCapacity_eq_log_inv_optimalOutput_zero hn, one_div, Real.log_inv, neg_neg,
    Real.exp_log (optimalOutput_real_singleton_pos (Nat.zero_le n))]
/-- Exponential form `P_{Y^\star}(n) = exp (-C(n))` (`n ≥ 1`). -/
theorem optimalOutput_real_self_eq_exp_neg {n : ℕ} (hn : 1 ≤ n) :
    (optimalOutput n).real {n} = Real.exp (-binomialCapacity n) := by
  rw [← optimalOutput_real_singleton_sub (le_rfl : n ≤ n), Nat.sub_self,
    optimalOutput_real_zero_eq_exp_neg hn]
private lemma strictMonoOn_pow_mul_one_sub_pow {n y : ℕ} (hn : 2 ≤ n) (hy : y + 2 ≤ n) :
    StrictMonoOn (fun x : ℝ ↦ x ^ (y + 1) * (1 - x) ^ (n - 1 - y)) (Set.Ioo 0 (1 / (n : ℝ))) := by
  set k := n - 1 - y
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (1 / (n : ℝ))) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  have h1sub : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ k) (-((k : ℝ) * (1 - x) ^ (k - 1))) x :=
    ((hasDerivAt_pow k (1 - x)).comp x h1sub).congr_deriv (by ring)
  have hd : HasDerivAt (fun z : ℝ ↦ z ^ (y + 1) * (1 - z) ^ k)
      (((y + 1 : ℕ) : ℝ) * x ^ y * (1 - x) ^ k +
        x ^ (y + 1) * (-((k : ℝ) * (1 - x) ^ (k - 1)))) x := (hasDerivAt_pow (y + 1) x).mul hd2
  rw [hd.deriv]
  have hpow : (1 - x) ^ k = (1 - x) ^ (k - 1) * (1 - x) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hsum : ((y + 1 : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : y + 1 + k = n)
  rw [show ((y + 1 : ℕ) : ℝ) * x ^ y * (1 - x) ^ k +
      x ^ (y + 1) * (-((k : ℝ) * (1 - x) ^ (k - 1))) =
      x ^ y * (1 - x) ^ (k - 1) * (((y + 1 : ℕ) : ℝ) - (n : ℝ) * x) by
    rw [hpow, pow_succ]; linear_combination -x ^ y * (1 - x) ^ (k - 1) * x * hsum]
  have h1n : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀
    (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]) (by positivity)
  have hnx : (n : ℝ) * x < 1 := (lt_div_iff₀' (by positivity : (0 : ℝ) < n)).mp hx.2
  have hy1 : (1 : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos y
  exact mul_pos (mul_pos (pow_pos hx.1 y) (pow_pos (by linarith [hx.2]) (k - 1))) (by linarith)
/-- **Proposition (`\label{prop:loc_info}`, Eq. `\label{eq:limit_supp_1}`)**: for every `n ≥ 1` and
CAID `μ`, at most one support point lies in `(0, 1 / n]`. -/
theorem IsCAID.support_inter_Ioc_inv_ncard_le_one {n : ℕ} (hn : 1 ≤ n) {μ : Measure I}
    (hμ : IsCAID n μ) :
    (μ.support ∩ {x : I | 0 < (x : ℝ) ∧ (x : ℝ) ≤ 1 / (n : ℝ)}).ncard ≤ 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hpair : ({0, 1} : Set I) = μ.support :=
      Set.eq_of_subset_of_ncard_le (hμ.pair_zero_one_subset_support le_rfl)
        (by simpa [Set.ncard_pair zero_ne_one_I] using hμ.support_ncard_le_two_add_half le_rfl)
        (hμ.finite_support le_rfl)
    have hinter : μ.support ∩ {x : I | 0 < (x : ℝ) ∧ (x : ℝ) ≤ 1 / ((1 : ℕ) : ℝ)} = {1} := by
      rw [← hpair]; ext x; rcases eq_or_ne x 1 with rfl | hx1
      · simp
      · simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hx1, or_false,
          iff_false, not_and]; rintro rfl ⟨h0, _⟩; exact lt_irrefl (0 : ℝ) h0
    rw [hinter, Set.ncard_singleton]
  · have hn2' : 2 ≤ n := hn2; let _ := ((isCAID_def n μ).mp hμ).1
    let S := μ.support ∩ {x : I | 0 < (x : ℝ) ∧ (x : ℝ) ≤ 1 / (n : ℝ)}
    have hfinS : S.Finite := (hμ.finite_support hn).subset Set.inter_subset_left
    by_contra hgt; change ¬ S.ncard ≤ 1 at hgt
    obtain ⟨u₁, hu₁T, u₂, hu₂T, hu_ne⟩ := Finset.one_lt_card.mp (by
      rw [← Set.ncard_eq_toFinset_card S hfinS]; omega : 1 < hfinS.toFinset.card)
    have hu₁ : u₁ ∈ S := hfinS.mem_toFinset.mp hu₁T
    have hu₂ : u₂ ∈ S := hfinS.mem_toFinset.mp hu₂T
    obtain ⟨x₁, hx₁, x₂, hx₂, hlt12⟩ : ∃ x₁ ∈ S, ∃ x₂ ∈ S, (x₁ : ℝ) < (x₂ : ℝ) := by
      rcases lt_or_gt_of_ne (Subtype.ext_iff.not.mp hu_ne) with h | h
      exacts [⟨u₁, hu₁, u₂, hu₂, h⟩, ⟨u₂, hu₂, u₁, hu₁, h⟩]
    let a : Fin 3 → ℝ := ![0, (x₁ : ℝ), (x₂ : ℝ)]
    have ha_mono : StrictMono a :=
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exacts [hx₁.2.1, hlt12]
    have ha_zero (j : Fin 3) : infoDensityReal n (optimalOutput n) (a j) = binomialCapacity n := by
      fin_cases j
      · simpa [a] using infoDensityReal_eq_capacity_of_mem_support hμ (hμ.zero_mem_support hn)
      · exact infoDensityReal_eq_capacity_of_mem_support hμ hx₁.1
      · exact infoDensityReal_eq_capacity_of_mem_support hμ hx₂.1
    obtain ⟨d, hd_mono, hd_mem, hd_zero⟩ := exists_strictMono_zeros_iteratedDeriv_two
      (k := 2) le_rfl ha_mono le_rfl (unitInterval.le_one x₂) ha_zero
    let d₀ := d ⟨0, by decide⟩; let d₁ := d ⟨1, by decide⟩
    have hd01 : d₀ < d₁ := hd_mono (by decide : (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩)
    have hd_Ioo (s : Fin 2) : d s ∈ Set.Ioo (0 : ℝ) (1 / (n : ℝ)) :=
      ⟨(hd_mem s).1, lt_of_lt_of_le (hd_mem s).2 hx₂.2.2⟩
    have h1n_le1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀
      (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2']) (by positivity)
    let w : ℕ → ℝ := fun y ↦ (n.choose y : ℝ) * (((n - y : ℕ) : ℝ) * (((n - y : ℕ) : ℝ) - 1)) *
      Real.log (condMean n μ y / condMean n μ (y + 1) *
        (condMean n μ (n - (y + 2)) / condMean n μ (n - (y + 1))))
    let φ : ℕ → ℝ → ℝ := fun y x ↦ x ^ (y + 1) * (1 - x) ^ (n - 1 - y)
    have hg_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / (n : ℝ))) :
        x * (1 - x) * iteratedDeriv 2 (infoDensityReal n (optimalOutput n)) x =
          (n : ℝ) + ∑ y ∈ Finset.range (n - 1), w y * φ y x := by
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_lt_of_le hx.2 h1n_le1⟩
      rw [iteratedDeriv_two_infoDensityReal_optimalOutput hn2' hμ hx01]
      have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx01.2).ne'
      rw [show x * (1 - x) * ((n : ℝ) / (x * (1 - x)) +
          infoDensitySecondDerivAux n μ x / (1 - x) ^ 2) =
          (n : ℝ) + x / (1 - x) * infoDensitySecondDerivAux n μ x by
        field_simp [hx01.1.ne', hx1]]
      congr 1; rw [infoDensitySecondDerivAux_def, binomialExpectReal_def, Finset.mul_sum,
        ← Nat.range_succ_eq_Iic, show n + 1 = (n - 1) + 2 by omega, Finset.sum_range_add]
      have htail : ∑ i ∈ Finset.range 2, x / (1 - x) *
          ((n.choose (n - 1 + i) : ℝ) * x ^ (n - 1 + i) * (1 - x) ^ (n - (n - 1 + i)) *
            (((n - (n - 1 + i) : ℕ) : ℝ) * (((n - (n - 1 + i) : ℕ) : ℝ) - 1) *
              Real.log (condMean n μ (n - 1 + i) / condComplMean n μ (n - 1 + i + 1) *
                (condComplMean n μ (n - 1 + i + 2) / condMean n μ (n - 1 + i + 1))))) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.mem_range] at hi; interval_cases i
          · rw [show n - (n - 1 + 0) = 1 by omega]; simp
          · rw [show n - (n - 1 + 1) = 0 by omega]; simp
      rw [htail, add_zero]; refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy2 : y + 2 ≤ n := by have := Finset.mem_range.mp hy; omega
      have hIoo_ne := hμ.measure_Ioo_ne_zero hn2'; have hsymm := hμ.map_symm_eq hn
      rw [condComplMean_eq_condMean_sub_of_symm hsymm (by omega : y + 1 ≤ n)
          (binomialOutput_singleton_ne_zero_of_measure_Ioo_ne_zero hIoo_ne (by omega)),
        condComplMean_eq_condMean_sub_of_symm hsymm hy2
          (binomialOutput_singleton_ne_zero_of_measure_Ioo_ne_zero hIoo_ne hy2),
        show condMean n μ y / condMean n μ (n - (y + 1)) *
          (condMean n μ (n - (y + 2)) / condMean n μ (y + 1)) =
          condMean n μ y / condMean n μ (y + 1) *
          (condMean n μ (n - (y + 2)) / condMean n μ (n - (y + 1))) by ring]
      dsimp only [w, φ]
      rw [show n - y = (n - 1 - y) + 1 by omega, pow_succ (1 - x), pow_succ x]; field_simp [hx1]
    have hw_np (y : ℕ) (hy : y ∈ Finset.range (n - 1)) : w y ≤ 0 := by
      have hy2 : y + 2 ≤ n := by have := Finset.mem_range.mp hy; omega
      have hIoo := hμ.measure_Ioo_ne_zero hn2'; have hmono := hμ.monotoneOn_condMean hn2'
      have hm1 := condMean_pos (n := n) (y := y) hIoo (by omega)
      have hm2 := condMean_pos (n := n) (y := y + 1) hIoo (by omega)
      have hm3 := condMean_pos (n := n) (y := n - (y + 2)) hIoo (by omega)
      have hm4 := condMean_pos (n := n) (y := n - (y + 1)) hIoo (by omega)
      have hr1_le : condMean n μ y / condMean n μ (y + 1) ≤ 1 :=
        (div_le_one hm2).mpr (hmono (by simp; omega) (by simp; omega) (by omega))
      have hr2_le : condMean n μ (n - (y + 2)) / condMean n μ (n - (y + 1)) ≤ 1 :=
        (div_le_one hm4).mpr (hmono (by simp) (by simp) (by omega))
      have hlog := Real.log_nonpos (mul_nonneg (div_pos hm1 hm2).le (div_pos hm3 hm4).le)
        (by nlinarith [(div_pos hm1 hm2).le, (div_pos hm3 hm4).le])
      have : (2 : ℝ) ≤ ((n - y : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - y)
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith))) hlog
    have hg0 : (n : ℝ) + ∑ y ∈ Finset.range (n - 1), w y * φ y d₀ = 0 := by
      rw [← hg_eq (hd_Ioo ⟨0, by decide⟩), hd_zero ⟨0, by decide⟩, mul_zero]
    have hg1 : (n : ℝ) + ∑ y ∈ Finset.range (n - 1), w y * φ y d₁ = 0 := by
      rw [← hg_eq (hd_Ioo ⟨1, by decide⟩), hd_zero ⟨1, by decide⟩, mul_zero]
    have hex_neg : ∃ y ∈ Finset.range (n - 1), w y < 0 := by
      by_contra hall; simp only [not_exists, not_and, not_lt] at hall
      rw [Finset.sum_eq_zero fun y hy ↦ by rw [le_antisymm (hw_np y hy) (hall y hy), zero_mul],
        add_zero] at hg0; exact (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) hg0
    obtain ⟨y₀, hy₀, hwy₀⟩ := hex_neg
    have hsum_lt : ∑ y ∈ Finset.range (n - 1), w y * φ y d₁ <
        ∑ y ∈ Finset.range (n - 1), w y * φ y d₀ :=
      Finset.sum_lt_sum (fun y hy ↦ mul_le_mul_of_nonpos_left
        (strictMonoOn_pow_mul_one_sub_pow hn2' (by have := Finset.mem_range.mp hy; omega)
          (hd_Ioo ⟨0, by decide⟩) (hd_Ioo ⟨1, by decide⟩) hd01).le (hw_np y hy))
        ⟨y₀, hy₀, mul_lt_mul_of_neg_left (strictMonoOn_pow_mul_one_sub_pow hn2'
          (by have := Finset.mem_range.mp hy₀; omega) (hd_Ioo ⟨0, by decide⟩)
          (hd_Ioo ⟨1, by decide⟩) hd01) hwy₀⟩
    linarith
/-- **Proposition (`\label{prop:loc_info}`, Eq. `\label{eq:limit_supp_2}`)**: for every `n ≥ 1` and
CAID `μ`, at most one support point lies in `[1 - 1 / n, 1)`. -/
theorem IsCAID.support_inter_Ico_one_sub_inv_ncard_le_one {n : ℕ} (hn : 1 ≤ n) {μ : Measure I}
    (hμ : IsCAID n μ) :
    (μ.support ∩ {x : I | 1 - 1 / (n : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < 1}).ncard ≤ 1 := by
  let S₁ := μ.support ∩ {x : I | 0 < (x : ℝ) ∧ (x : ℝ) ≤ 1 / (n : ℝ)}
  let S₂ := μ.support ∩ {x : I | 1 - 1 / (n : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < 1}
  have himg : unitInterval.symm '' S₂ ⊆ S₁ := by
    rintro _ ⟨x, ⟨hx_supp, hx_lo, hx_hi⟩, rfl⟩
    refine ⟨(hμ.symm_mem_support_iff hn).mpr hx_supp, ?_, ?_⟩ <;>
      simp only [unitInterval.coe_symm_eq] <;> linarith
  exact (Set.ncard_image_of_injective S₂ unitInterval.symm_involutive.injective).symm.trans_le <|
    (Set.ncard_le_ncard himg ((hμ.finite_support hn).subset Set.inter_subset_left)).trans
      (hμ.support_inter_Ioc_inv_ncard_le_one hn)

/-! ### 6. Section VI-G, Table I, and Appendix C: Exact closed forms for $n = 1, 2, 3$ -/
/-- Midpoint `1 / 2` in `unitInterval`. -/
noncomputable def midpointUnitInterval : I := ⟨1 / 2, by norm_num⟩
theorem midpointUnitInterval_def : midpointUnitInterval = (⟨1 / 2, by norm_num⟩ : I) := by rfl
@[simp, grind =] theorem coe_midpointUnitInterval : (midpointUnitInterval : ℝ) = 1 / 2 := by rfl
@[simp, grind =] theorem symm_midpointUnitInterval :
    unitInterval.symm midpointUnitInterval = midpointUnitInterval := by
  ext; simp [midpointUnitInterval]; norm_num
private lemma zero_ne_mid_I : (0 : I) ≠ midpointUnitInterval :=
  fun h ↦ by have := congrArg Subtype.val h; norm_num [midpointUnitInterval] at this
private lemma mid_ne_one_I : midpointUnitInterval ≠ (1 : I) :=
  fun h ↦ by have := congrArg Subtype.val h; norm_num [midpointUnitInterval] at this
private lemma optimalOutput_eq_of_Iic {n : ℕ} {ν : Measure ℕ}
    (hIic : ∀ y ≤ n, ν {y} = ENNReal.ofReal ((optimalOutput n).real {y}))
    (hgt : ∀ y > n, ν {y} = 0) : optimalOutput n = ν :=
  Measure.ext_of_singleton fun y ↦ (le_or_gt y n).elim
    (fun hy ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans (hIic y hy).symm)
    (fun hy ↦ by rw [← binomialOutput_optimalInput, binomialOutput_singleton_of_lt _ hy, hgt y hy])
/-- **Table I (`n = 1`, support)**: `(optimalInput 1).support = {0, 1}`. -/
theorem support_optimalInput_one : (optimalInput 1).support = {0, 1} :=
  (Set.eq_of_subset_of_ncard_le ((isCAID_optimalInput 1).pair_zero_one_subset_support le_rfl)
    (by simpa [Set.ncard_pair zero_ne_one_I] using
      (isCAID_optimalInput 1).support_ncard_le_two_add_half le_rfl)
    (finite_support_optimalInput le_rfl)).symm
/-- **Table I (`n = 1`, optimal input)**: `optimalInput 1 = (1/2) δ_0 + (1/2) δ_1`. -/
theorem optimalInput_one :
    optimalInput 1 = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 := by
  have hs : (optimalInput 1).support ⊆ (({0, 1} : Finset I) : Set I) := by
    simp [support_optimalInput_one]
  have hsum := eq_sum_dirac_of_support_subset hs; rw [Finset.sum_pair zero_ne_one_I] at hsum
  have htot := sum_measureReal_of_support_subset hs; rw [Finset.sum_pair zero_ne_one_I] at htot
  have hsymm : (optimalInput 1).real {1} = (optimalInput 1).real {0} := by
    simpa using (isCAID_optimalInput 1).measureReal_singleton_symm le_rfl 0
  have hr0 : (optimalInput 1).real {0} = 1 / 2 := by linarith
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [hsum, measure_singleton_eq_of_real _ 0 hr0,
    measure_singleton_eq_of_real _ 1 (hsymm.trans hr0), hhalf]
/-- **Table I (`n = 1`, optimal output)**: `optimalOutput 1 = (1/2) δ_0 + (1/2) δ_1`. -/
theorem optimalOutput_one :
    optimalOutput 1 = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 := by
  rw [← binomialOutput_optimalInput, optimalInput_one, binomialOutput_add, binomialOutput_smul,
    binomialOutput_smul, binomialOutput_dirac, binomialOutput_dirac, binomialKernel_zero_right,
    binomialKernel_one_right]
/-- **Table I & Appendix C.1 (`n = 1`, capacity)**: `binomialCapacity 1 = log 2`. -/
theorem binomialCapacity_one : binomialCapacity 1 = Real.log 2 := by
  have hp0 : (optimalOutput 1).real {0} = 1 / 2 := by
    rw [optimalOutput_one, Measure.real, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      Measure.dirac_apply' _ (measurableSet_singleton 0)]; norm_num
  rw [binomialCapacity_eq_log_inv_optimalOutput_zero le_rfl, hp0]; norm_num
private lemma support_optimalInput_eq_three_point {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3) :
    (optimalInput n).support = {0, midpointUnitInterval, 1} := by
  have hμ := isCAID_optimalInput n; have hfin := finite_support_optimalInput (by omega : 1 ≤ n)
  have hex : ∃ x ∈ (optimalInput n).support, x ∈ Set.Ioo (0 : I) 1 := by
    by_contra hall; simp only [not_exists, not_and] at hall
    have hsub : (optimalInput n).support ⊆ (({0, 1} : Finset I) : Set I) := fun x hx ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases eq_or_lt_of_le (unitInterval.nonneg x) with h0 | h0
      · exact Or.inl (Subtype.ext h0.symm)
      · rcases eq_or_lt_of_le (unitInterval.le_one x) with h1 | h1
        exacts [Or.inr (Subtype.ext h1), False.elim (hall x hx ⟨h0, h1⟩)]
    apply hμ.measure_Ioo_ne_zero hn2
    rw [eq_sum_dirac_of_support_subset hsub, Finset.sum_pair zero_ne_one_I, add_apply, smul_apply,
      smul_apply, Measure.dirac_apply' _ isOpen_Ioo.measurableSet,
      Measure.dirac_apply' _ isOpen_Ioo.measurableSet]; simp
  obtain ⟨x, hx_supp, hx0, hx1⟩ := hex
  have hx0_r : 0 < (x : ℝ) := hx0; have hx1_r : (x : ℝ) < 1 := hx1
  have h3sub : ({0, x, 1} : Set I) ⊆ (optimalInput n).support := by
    rintro z (rfl | rfl | rfl)
    exacts [hμ.zero_mem_support (by omega), hx_supp, hμ.one_mem_support (by omega)]
  have h3card : ({0, x, 1} : Set I).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hx0.ne'.symm]), Set.ncard_pair hx1.ne]
  have heq : (optimalInput n).support = {0, x, 1} := (Set.eq_of_subset_of_ncard_le h3sub
    (h3card ▸ (by have := hμ.support_ncard_le_two_add_half (by omega); omega)) hfin).symm
  rcases heq ▸ (hμ.symm_mem_support_iff (by omega)).mpr hx_supp with h0 | hx_eq | h1
  · have h := congrArg Subtype.val h0
    simp only [unitInterval.coe_symm_eq, Set.Icc.coe_zero] at h; linarith
  · have h := congrArg Subtype.val hx_eq; simp only [unitInterval.coe_symm_eq] at h
    have hmid : x = midpointUnitInterval :=
      Subtype.ext (by dsimp [midpointUnitInterval]; linarith)
    rwa [hmid] at heq
  · simp only [Set.mem_singleton_iff] at h1; have h' := congrArg Subtype.val h1
    simp only [unitInterval.coe_symm_eq, Set.Icc.coe_one] at h'; linarith
private lemma three_point_decomp {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3) :
    0 < (optimalInput n).real {0} ∧ 0 < (optimalInput n).real {midpointUnitInterval} ∧
      2 * (optimalInput n).real {0} + (optimalInput n).real {midpointUnitInterval} = 1 ∧
      (optimalInput n).real {1} = (optimalInput n).real {0} ∧
      optimalInput n = ENNReal.ofReal ((optimalInput n).real {0}) • Measure.dirac 0 +
        ENNReal.ofReal ((optimalInput n).real {midpointUnitInterval}) •
          Measure.dirac midpointUnitInterval +
        ENNReal.ofReal ((optimalInput n).real {0}) • Measure.dirac 1 ∧
      ∀ y, (optimalOutput n).real {y} =
        (optimalInput n).real {0} * ((n.choose y : ℝ) * 0 ^ y * 1 ^ (n - y)) +
        (optimalInput n).real {midpointUnitInterval} *
          ((n.choose y : ℝ) * (1 / 2) ^ y * (1 / 2) ^ (n - y)) +
        (optimalInput n).real {0} * ((n.choose y : ℝ) * 1 ^ y * 0 ^ (n - y)) := by
  have hsupp := support_optimalInput_eq_three_point hn2 hn3
  have hfin := finite_support_optimalInput (by omega : 1 ≤ n)
  have hq1 : (optimalInput n).real {1} = (optimalInput n).real {0} := by
    simpa using (isCAID_optimalInput n).measureReal_singleton_symm (by omega) 0
  let F : Finset I := {0, midpointUnitInterval, 1}
  have hs : (optimalInput n).support ⊆ (F : Set I) := by simp [F, hsupp]
  have hF_not : (0 : I) ∉ ({midpointUnitInterval, 1} : Finset I) := by simp [zero_ne_mid_I]
  have hsum := eq_sum_dirac_of_support_subset hs
  rw [Finset.sum_insert hF_not, Finset.sum_pair mid_ne_one_I,
    measure_singleton_eq_of_real _ 0 rfl, measure_singleton_eq_of_real _ midpointUnitInterval rfl,
    measure_singleton_eq_of_real _ 1 hq1, ← add_assoc] at hsum
  have htot := sum_measureReal_of_support_subset hs
  rw [Finset.sum_insert hF_not, Finset.sum_pair mid_ne_one_I, hq1] at htot
  refine ⟨(mem_support_iff_measureReal_pos hfin).mp (by rw [hsupp]; simp),
    (mem_support_iff_measureReal_pos hfin).mp (by rw [hsupp]; simp),
    by linarith, hq1, hsum, fun y ↦ ?_⟩
  rw [← binomialOutput_optimalInput, binomialOutput_real_of_support_subset hs y,
    Finset.sum_insert hF_not, Finset.sum_pair mid_ne_one_I, hq1,
    binomialKernel_real_singleton, binomialKernel_real_singleton, binomialKernel_real_singleton]
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, coe_midpointUnitInterval, sub_zero, sub_self]
  norm_num; ring
private lemma infoDensity_mid_three_point {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3) :
    ∑ y ∈ Finset.Iic n, ((n.choose y : ℝ) * (1 / 2) ^ n) *
      Real.log (((n.choose y : ℝ) * (1 / 2) ^ n) / (optimalOutput n).real {y}) =
      Real.log (1 / (optimalOutput n).real {0}) := by
  have hmid : infoDensity n midpointUnitInterval (optimalOutput n) = binomialCapacity n := by
    rw [← infoDensityReal_coe]
    exact infoDensityReal_eq_capacity_of_mem_support (isCAID_optimalInput n)
      (by rw [support_optimalInput_eq_three_point hn2 hn3]; simp)
  rw [infoDensity_eq_sum midpointUnitInterval (fun _ hy ↦ optimalOutput_singleton_ne_zero hy),
    binomialCapacity_eq_log_inv_optimalOutput_zero (by omega)] at hmid
  refine Eq.trans ?_ hmid; refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [binomialKernel_real_singleton, coe_midpointUnitInterval]
  have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have hpow : (n.choose y : ℝ) * (1 / 2) ^ y * (1 / 2) ^ (n - y) =
      (n.choose y : ℝ) * (1 / 2) ^ n := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Finset.mem_Iic.mp hy)]
  rw [hhalf, hpow]
/-- **Table I & Appendix C.2 (`n = 2`, support)**. -/
theorem support_optimalInput_two : (optimalInput 2).support = {0, midpointUnitInterval, 1} :=
  support_optimalInput_eq_three_point le_rfl (by decide)
/-- **Table I & Appendix C.2 (`n = 2`, input PMF)**. -/
theorem optimalInput_two_real :
    (optimalInput 2).real {0} = 15 / 34 ∧
      (optimalInput 2).real {midpointUnitInterval} = 2 / 17 ∧
      (optimalInput 2).real {1} = 15 / 34 := by
  obtain ⟨_, hp_pos, htot, hq1, _, hout⟩ := three_point_decomp (n := 2) le_rfl (by decide)
  set q := (optimalInput 2).real {0}; set p := (optimalInput 2).real {midpointUnitInterval}
  have hy0 : (optimalOutput 2).real {0} = q + p / 4 := by rw [hout 0]; norm_num [Nat.choose]; ring
  have hy1 : (optimalOutput 2).real {1} = p / 2 := by rw [hout 1]; norm_num [Nat.choose]; ring
  have hy2 : (optimalOutput 2).real {2} = q + p / 4 := by rw [hout 2]; norm_num [Nat.choose]; ring
  have hmid := infoDensity_mid_three_point (n := 2) le_rfl (by decide)
  rw [show Finset.Iic 2 = ({0, 1, 2} : Finset ℕ) by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), hy0, hy1, hy2] at hmid; norm_num [Nat.choose] at hmid
  have hqp_pos : 0 < q + p / 4 := by positivity
  rw [show (1 / 4 : ℝ) / (q + p / 4) = (4 * (q + p / 4))⁻¹ by field_simp,
    show (1 / 2 : ℝ) / (p / 2) = p⁻¹ by field_simp, Real.log_inv, Real.log_inv] at hmid
  have hrat := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity)) (show Real.log ((q + p / 4) ^ 2) =
      Real.log (4 * (q + p / 4) * p) by
        rw [Real.log_pow, Real.log_mul (by positivity) hp_pos.ne']; linarith)
  have hrel : q + p / 4 = 4 * p := by nlinarith
  exact ⟨by linarith, by linarith, by linarith⟩
/-- **Table I (`n = 2`, optimal input measure)**. -/
theorem optimalInput_two :
    optimalInput 2 = ENNReal.ofReal (15 / 34) • Measure.dirac 0 +
      ENNReal.ofReal (2 / 17) • Measure.dirac midpointUnitInterval +
      ENNReal.ofReal (15 / 34) • Measure.dirac 1 := by
  obtain ⟨_, _, _, _, hsum, _⟩ := three_point_decomp (n := 2) le_rfl (by decide)
  obtain ⟨h0, hm, _⟩ := optimalInput_two_real; rw [hsum, h0, hm]
/-- **Table I (`n = 2`, output PMF)**. -/
theorem optimalOutput_two_real :
    (optimalOutput 2).real {0} = 8 / 17 ∧
      (optimalOutput 2).real {1} = 1 / 17 ∧
      (optimalOutput 2).real {2} = 8 / 17 := by
  obtain ⟨_, _, _, _, _, hout⟩ := three_point_decomp (n := 2) le_rfl (by decide)
  obtain ⟨h0, hm, _⟩ := optimalInput_two_real
  refine ⟨?_, ?_, ?_⟩ <;> rw [hout, h0, hm] <;> norm_num [Nat.choose]
/-- **Table I (`n = 2`, optimal output measure)**. -/
theorem optimalOutput_two :
    optimalOutput 2 = ENNReal.ofReal (8 / 17) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 17) • Measure.dirac 1 +
      ENNReal.ofReal (8 / 17) • Measure.dirac 2 := by
  obtain ⟨h0, h1, h2⟩ := optimalOutput_two_real
  exact optimalOutput_eq_of_Iic
    (fun y hy ↦ by interval_cases y <;>
      simp [h0, h1, h2, Measure.dirac_apply' _ (measurableSet_singleton _)])
    (fun y hy ↦ by simp [Measure.dirac_apply' _ (measurableSet_singleton y),
      show y ≠ 0 by omega, show y ≠ 1 by omega, show y ≠ 2 by omega])
/-- **Table I & Appendix C.2 (`n = 2`, capacity)**: `binomialCapacity 2 = log (17 / 8)`. -/
theorem binomialCapacity_two : binomialCapacity 2 = Real.log (17 / 8) := by
  rw [binomialCapacity_eq_log_inv_optimalOutput_zero (by decide), optimalOutput_two_real.1]
  norm_num
/-- **Table I & Appendix C.3 (`n = 3`, support)**. -/
theorem support_optimalInput_three : (optimalInput 3).support = {0, midpointUnitInterval, 1} :=
  support_optimalInput_eq_three_point (by decide) le_rfl
/-- **Table I & Appendix C.3 (`n = 3`, input PMF)**. -/
theorem optimalInput_three_real :
    (optimalInput 3).real {0} = 15 / 38 ∧
      (optimalInput 3).real {midpointUnitInterval} = 4 / 19 ∧
      (optimalInput 3).real {1} = 15 / 38 := by
  obtain ⟨_, hp_pos, htot, hq1, _, hout⟩ := three_point_decomp (n := 3) (by decide) le_rfl
  set q := (optimalInput 3).real {0}; set p := (optimalInput 3).real {midpointUnitInterval}
  have hy0 : (optimalOutput 3).real {0} = q + p / 8 := by rw [hout 0]; norm_num [Nat.choose]; ring
  have hy1 : (optimalOutput 3).real {1} = 3 * p / 8 := by rw [hout 1]; norm_num [Nat.choose]; ring
  have hy2 : (optimalOutput 3).real {2} = 3 * p / 8 := by rw [hout 2]; norm_num [Nat.choose]; ring
  have hy3 : (optimalOutput 3).real {3} = q + p / 8 := by rw [hout 3]; norm_num [Nat.choose]; ring
  have hmid := infoDensity_mid_three_point (n := 3) (by decide) le_rfl
  rw [show Finset.Iic 3 = ({0, 1, 2, 3} : Finset ℕ) by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), hy0, hy1, hy2, hy3] at hmid
  norm_num [Nat.choose] at hmid; have hqp_pos : 0 < q + p / 8 := by positivity
  rw [show (1 / 8 : ℝ) / (q + p / 8) = (8 * (q + p / 8))⁻¹ by field_simp,
    show (3 / 8 : ℝ) / (3 * p / 8) = p⁻¹ by field_simp, Real.log_inv, Real.log_inv] at hmid
  have hrat := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity)) (show Real.log ((q + p / 8) ^ 4) =
      Real.log (8 * (q + p / 8) * p ^ 3) by
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]; linarith)
  have hcube : (q + p / 8) ^ 3 = (2 * p) ^ 3 := by nlinarith
  have hrel : q + p / 8 = 2 * p := (Odd.strictMono_pow (by decide : Odd 3)).injective hcube
  exact ⟨by linarith, by linarith, by linarith⟩
/-- **Table I (`n = 3`, optimal input measure)**. -/
theorem optimalInput_three :
    optimalInput 3 = ENNReal.ofReal (15 / 38) • Measure.dirac 0 +
      ENNReal.ofReal (4 / 19) • Measure.dirac midpointUnitInterval +
      ENNReal.ofReal (15 / 38) • Measure.dirac 1 := by
  obtain ⟨_, _, _, _, hsum, _⟩ := three_point_decomp (n := 3) (by decide) le_rfl
  obtain ⟨h0, hm, _⟩ := optimalInput_three_real; rw [hsum, h0, hm]
/-- **Table I & Appendix C.3 (`n = 3`, output PMF)**. -/
theorem optimalOutput_three_real :
    (optimalOutput 3).real {0} = 8 / 19 ∧
      (optimalOutput 3).real {1} = 3 / 38 ∧
      (optimalOutput 3).real {2} = 3 / 38 ∧
      (optimalOutput 3).real {3} = 8 / 19 := by
  obtain ⟨_, _, _, _, _, hout⟩ := three_point_decomp (n := 3) (by decide) le_rfl
  obtain ⟨h0, hm, _⟩ := optimalInput_three_real
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hout, h0, hm] <;> norm_num [Nat.choose]
/-- **Table I (`n = 3`, optimal output measure)**. -/
theorem optimalOutput_three :
    optimalOutput 3 = ENNReal.ofReal (8 / 19) • Measure.dirac 0 +
      ENNReal.ofReal (3 / 38) • Measure.dirac 1 +
      ENNReal.ofReal (3 / 38) • Measure.dirac 2 +
      ENNReal.ofReal (8 / 19) • Measure.dirac 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := optimalOutput_three_real
  exact optimalOutput_eq_of_Iic
    (fun y hy ↦ by interval_cases y <;>
      simp [h0, h1, h2, h3, Measure.dirac_apply' _ (measurableSet_singleton _)])
    (fun y hy ↦ by simp [Measure.dirac_apply' _ (measurableSet_singleton y),
      show y ≠ 0 by omega, show y ≠ 1 by omega, show y ≠ 2 by omega, show y ≠ 3 by omega])
/-- **Table I & Appendix C.3 (`n = 3`, capacity)**: `binomialCapacity 3 = log (19 / 8)`. -/
theorem binomialCapacity_three : binomialCapacity 3 = Real.log (19 / 8) := by
  rw [binomialCapacity_eq_log_inv_optimalOutput_zero (by decide), optimalOutput_three_real.1]
  norm_num
end Papers.arxiv_2607_02683

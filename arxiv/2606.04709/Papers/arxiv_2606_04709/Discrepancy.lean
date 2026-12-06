module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "A Bias-Corrected Weighted
   Logistic Model for Gene Regulatory Networks: Functional Equivalence with the
   Product-of-Logistics and Comparison with Weighted-Sum Formulations", arXiv:2606.04709,
   https://arxiv.org/abs/2606.04709. Original paper copyright (c) 2026 Ismail Belgacem, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Papers.arxiv_2606_04709.Comparison
public import TauCeti.Analysis.Analytic.Submanifold.Basic
public import TauCeti.Geometry.Manifold.RegularValue

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Powerset
import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Transport
import TauCeti.Geometry.Manifold.RegularValue.Level

/-!
# Three-Point Matching, Exact Algebraic Discrepancy, and Vanishing Set (§§4.1–4.2)

Formalization of Sections 4.1–4.2 (Theorem 2, Theorem 3, Corollary 2, Corollary 3,
`journal_paper.tex:1245–1499`) of Ismail Belgacem, *A Bias-Corrected Weighted Logistic Model for
Gene Regulatory Networks: Functional Equivalence with the Product-of-Logistics and Comparison with
Weighted-Sum Formulations* (`arXiv:2606.04709`).

## Main declarations

- **Three-point matching (§4.1)**: `RegulatoryNetwork.tendstoUniformlyOn_bcwReg_nhdsGT_zero`,
  `RegulatoryNetwork.tendsto_bcwReg_of_tendsto_atTop`,
  `RegulatoryNetwork.tendsto_bcwReg_of_tendsto_atBot`, `RegulatoryNetwork.thm_three_point`.
- **Algebraic discrepancy identity (§4.2)**: `properNonemptySubsets`,
  `mem_properNonemptySubsets_iff`, `card_properNonemptySubsets`, `prodSigmoid`,
  `prodSigmoid_sub_bcw_eq`, `RegulatoryNetwork.prodReg_sub_bcwReg_eq`,
  `RegulatoryNetwork.prodReg_div_bcwReg_eq`,
  `RegulatoryNetwork.prodReg_div_bcwReg_at_criticalPoint`,
  `RegulatoryNetwork.tendsto_prodReg_div_bcwReg_of_tendsto_atTop`,
  `RegulatoryNetwork.tendsto_prodReg_div_bcwReg_of_tendsto_atBot`.
- **Vanishing set and analytic submanifold (Corollary 3, `journal_paper.tex:1445–1499`)**:
  `discrepancyPhi`, `discrepancyPhiVec`,
  `RegulatoryNetwork.prodReg_eq_bcwReg_iff_discrepancyPhi_eq_zero`,
  `discrepancyPhi_zero`, `discrepancyPhi_eq_zero_forall_iff`,
  `discrepancyPhi_pos_of_nonneg_ne_zero`, `discrepancyPhi_neg_of_nonpos_ne_zero`,
  `isRegularValue_discrepancyPhiVec_zero`, `isAnalyticSubmanifold_discrepancyPhiVec_zero`,
  `discrepancyPhiVec_atTop_counterexample`, `discrepancyPhiVec_atBot_counterexample`,
  `discrepancyPhi_tendsto_atTop`, `discrepancyPhi_tendsto_atBot`,
  `RegulatoryNetwork.tendsto_prodReg_sub_bcwReg_of_tendsto_atTop`,
  `RegulatoryNetwork.tendsto_prodReg_sub_bcwReg_of_tendsto_atBot`.

## Source correspondence

From `journal_paper.tex` (`arXiv:2606.04709`):

- Section 4.1, Theorem 2 (`journal_paper.tex:1242–1264`):
  `RegulatoryNetwork.tendstoUniformlyOn_bcwReg_nhdsGT_zero`,
  `RegulatoryNetwork.tendsto_bcwReg_of_tendsto_atTop`,
  `RegulatoryNetwork.tendsto_bcwReg_of_tendsto_atBot`, `RegulatoryNetwork.thm_three_point`.
- Theorem 3, Eq. (27) (`journal_paper.tex:1351–1365`): `properNonemptySubsets`,
  `prodSigmoid_sub_bcw_eq`, `RegulatoryNetwork.prodReg_sub_bcwReg_eq`.
- Corollary 2, Eq. (28) (`journal_paper.tex:1403–1416`): `RegulatoryNetwork.prodReg_div_bcwReg_eq`,
  `RegulatoryNetwork.prodReg_div_bcwReg_at_criticalPoint`,
  `RegulatoryNetwork.tendsto_prodReg_div_bcwReg_of_tendsto_atTop`,
  `RegulatoryNetwork.tendsto_prodReg_div_bcwReg_of_tendsto_atBot`.
- Corollary 3, Eq. (29) (`journal_paper.tex:1445–1476`): `discrepancyPhi`, `discrepancyPhiVec`,
  `RegulatoryNetwork.prodReg_eq_bcwReg_iff_discrepancyPhi_eq_zero`,
  `discrepancyPhi_pos_of_nonneg_ne_zero`, `discrepancyPhi_neg_of_nonpos_ne_zero`,
  `isRegularValue_discrepancyPhiVec_zero`, `isAnalyticSubmanifold_discrepancyPhiVec_zero`,
  `discrepancyPhiVec_atTop_counterexample`, `discrepancyPhiVec_atBot_counterexample`,
  `discrepancyPhi_tendsto_atTop`, `discrepancyPhi_tendsto_atBot`,
  `RegulatoryNetwork.tendsto_prodReg_sub_bcwReg_of_tendsto_atTop`,
  `RegulatoryNetwork.tendsto_prodReg_sub_bcwReg_of_tendsto_atBot`.

## Formalization Notes

- In Corollary 3 items (ii)–(iii) (`journal_paper.tex:1459–1463`, `arXiv:2606.04709`), the
  unnormalized sum `Φ_i(u) = ∑_{T ∈ 𝒯_i} (e^{u_T} - 1)` does not tend to `0` when `m_i ≥ 2`:
  it diverges to `+∞` under `u_j → +∞` and converges to `-(2^{m_i} - 2) < 0` under
  `u_j → -∞`; it is the regulatory discrepancy `f_i^{prod} - f_i^{wgt,bc}` that tends to `0`. See
  `discrepancyPhiVec_atTop_counterexample`, `discrepancyPhiVec_atBot_counterexample`,
  `discrepancyPhi_tendsto_atTop`, `discrepancyPhi_tendsto_atBot`,
  `RegulatoryNetwork.tendsto_prodReg_sub_bcwReg_of_tendsto_atTop`, and
  `RegulatoryNetwork.tendsto_prodReg_sub_bcwReg_of_tendsto_atBot`.
-/

public section

open Filter Function Set
open scoped BigOperators ContDiff Manifold NNReal Topology

namespace Papers.arxiv_2606_04709

/-! ### 1. Three-Point Matching (§4.1) -/

section ThreePointMatching

private lemma two_pow_sub_one_pos' {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
  linarith [pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hm]

private lemma sigmoid_mul_one_sub_le_quarter'' (z : ℝ) :
    Real.sigmoid z * (1 - Real.sigmoid z) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]

private lemma abs_sigmoid_sub_le' (a b : ℝ) :
    |Real.sigmoid a - Real.sigmoid b| ≤ |a - b| / 4 := by
  have hlip : LipschitzWith (1 / 4 : ℝ≥0) Real.sigmoid := by
    refine lipschitzWith_of_nnNorm_deriv_le differentiable_sigmoid fun z ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, congrFun Real.deriv_sigmoid z,
      abs_of_pos (mul_pos (Real.sigmoid_pos z) (sub_pos.mpr (Real.sigmoid_lt_one z)))]
    exact_mod_cast sigmoid_mul_one_sub_le_quarter'' z
  simpa [Real.dist_eq, div_eq_inv_mul] using hlip.dist_le_mul a b

private lemma sigmoid_neg_log_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    Real.sigmoid (-Real.log ((2 : ℝ) ^ m - 1)) = (1 / 2 : ℝ) ^ m := by
  have hpos := two_pow_sub_one_pos' hm
  rw [Real.sigmoid_def, neg_neg, Real.exp_log hpos, one_div,
    show 1 + ((2 : ℝ) ^ m - 1) = (2 : ℝ) ^ m by ring, ← inv_pow]

private lemma tendsto_sum_atTop_of_nonempty' {α ι : Type*} {l : Filter α} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ j ∈ s, Tendsto (f j) l atTop) :
    Tendsto (fun a ↦ ∑ j ∈ s, f j a) l atTop := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert j₀ t hj₀ ih =>
    simp only [Finset.sum_insert hj₀]
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simpa using hf j₀ (Finset.mem_insert_self j₀ _)
    · exact (hf j₀ (Finset.mem_insert_self j₀ _)).atTop_add_atTop
        (ih hne fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_sum_atBot_of_nonempty' {α ι : Type*} {l : Filter α} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ j ∈ s, Tendsto (f j) l atBot) :
    Tendsto (fun a ↦ ∑ j ∈ s, f j a) l atBot := by
  have hsum := tendsto_sum_atTop_of_nonempty' hs fun j hj ↦ tendsto_neg_atBot_atTop.comp (hf j hj)
  rw [show (fun a ↦ ∑ j ∈ s, f j a) = fun a ↦ -∑ j ∈ s, -f j a by
    ext a; simp [Finset.sum_neg_distrib]]
  exact tendsto_neg_atTop_atBot.comp hsum

namespace RegulatoryNetwork

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- Low-steepness limit (bias-corrected weighted form): for `m_i ≥ 1`, as `λ → 0⁺`, `f_i^{wgt,bc}`
converges uniformly on every compact set `K ⊆ ℝ^n` to `(1 / 2)^{m_i}`. -/
theorem tendstoUniformlyOn_bcwReg_nhdsGT_zero {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {i : Fin n} (hm : 1 ≤ G.inDegree i) :
    TendstoUniformlyOn (fun lam x ↦ (G.withSteepness lam).bcwReg i x)
      (fun _ ↦ (1 / 2 : ℝ) ^ G.inDegree i) (𝓝[>] 0) K := by
  have hcont : Continuous fun x : Fin n → ℝ ↦ |G.weightedSum i x| := by
    rw [funext (G.weightedSum_def i)]; fun_prop
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  let M : ℝ := max C 1
  have hMpos : 0 < M := by positivity
  have hMb : ∀ x ∈ K, |G.weightedSum i x| ≤ M := fun x hx ↦
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC x hx)).trans (le_max_left C 1)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 4 * ε / M by positivity)] with lam hlam x hx
  rw [Real.dist_eq, abs_sub_comm,
    (G.withSteepness lam).bcwReg_eq_sigmoid_sub_log hlam.1.ne' x]
  simp only [lam_withSteepness, weightedSum_withSteepness, inDegree_withSteepness]
  rw [← sigmoid_neg_log_two_pow_sub_one hm]
  have hstep := abs_sigmoid_sub_le'
    (lam * G.weightedSum i x - Real.log ((2 : ℝ) ^ G.inDegree i - 1))
    (-Real.log ((2 : ℝ) ^ G.inDegree i - 1))
  rw [sub_neg_eq_add, sub_add_cancel, abs_mul, abs_of_pos hlam.1] at hstep
  exact (hstep.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hMb x hx) hlam.1.le) (by norm_num))).trans_lt
      (by linarith [(lt_div_iff₀ hMpos).mp hlam.2])

/-- Joint positive saturation (bias-corrected weighted form): if `m_i ≥ 1`, `λ ≠ 0`, and
`u_j = w_{ij} λ (x_j - θ_{ij}) → +∞` for every regulator `j ∈ regulators i`, then
`f_i^{wgt,bc} → 1`. -/
theorem tendsto_bcwReg_of_tendsto_atTop {α : Type*} {l : Filter α} {x : α → Fin n → ℝ}
    {i : Fin n} (hm : 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0)
    (hu : ∀ j ∈ G.regulators i, Tendsto (fun a ↦ G.scaledInput i j (x a)) l atTop) :
    Tendsto (fun a ↦ G.bcwReg i (x a)) l (𝓝 1) := by
  rw [inDegree_def] at hm
  have hsum := tendsto_sum_atTop_of_nonempty' (Finset.card_pos.mp (by omega)) hu
  have hshift := hsum.atTop_add (tendsto_const_nhds (x := -Real.log ((2 : ℝ) ^ G.inDegree i - 1)))
  refine (Real.tendsto_sigmoid_atTop.comp hshift).congr fun a ↦ ?_
  rw [Function.comp_apply, G.bcwReg_eq_sigmoid_sub_log hlam (x a),
    G.lam_mul_weightedSum_eq_sum_scaledInput i (x a), ← sub_eq_add_neg]

/-- Joint negative saturation (bias-corrected weighted form): if `m_i ≥ 1`, `λ ≠ 0`, and
`u_j = w_{ij} λ (x_j - θ_{ij}) → -∞` for every regulator `j ∈ regulators i`, then
`f_i^{wgt,bc} → 0`. -/
theorem tendsto_bcwReg_of_tendsto_atBot {α : Type*} {l : Filter α} {x : α → Fin n → ℝ}
    {i : Fin n} (hm : 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0)
    (hu : ∀ j ∈ G.regulators i, Tendsto (fun a ↦ G.scaledInput i j (x a)) l atBot) :
    Tendsto (fun a ↦ G.bcwReg i (x a)) l (𝓝 0) := by
  rw [inDegree_def] at hm
  have hsum := tendsto_sum_atBot_of_nonempty' (Finset.card_pos.mp (by omega)) hu
  have hshift := hsum.atBot_add (tendsto_const_nhds (x := -Real.log ((2 : ℝ) ^ G.inDegree i - 1)))
  refine (Real.tendsto_sigmoid_atBot.comp hshift).congr fun a ↦ ?_
  rw [Function.comp_apply, G.bcwReg_eq_sigmoid_sub_log hlam (x a),
    G.lam_mul_weightedSum_eq_sum_scaledInput i (x a), ← sub_eq_add_neg]

/-- Three-point matching theorem (`thm:three_point`): for `m_i ≥ 1` and `λ ≠ 0`, `f_i^{wgt,bc}`
matches `f_i^{prod}` at (a) the critical point, (b) the low-steepness limit uniformly on every
compact `K ⊆ ℝ^n`, and (c) both joint positive and joint negative saturation limits. -/
theorem thm_three_point {i : Fin n} (hm : 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0) :
    (∀ x, G.IsCriticalPointAt i x →
        G.prodReg i x = (1 / 2 : ℝ) ^ G.inDegree i ∧
          G.bcwReg i x = (1 / 2 : ℝ) ^ G.inDegree i) ∧
      (∀ K : Set (Fin n → ℝ), IsCompact K →
        TendstoUniformlyOn (fun lam x ↦ (G.withSteepness lam).prodReg i x)
          (fun _ ↦ (1 / 2 : ℝ) ^ G.inDegree i) (𝓝[>] 0) K ∧
        TendstoUniformlyOn (fun lam x ↦ (G.withSteepness lam).bcwReg i x)
          (fun _ ↦ (1 / 2 : ℝ) ^ G.inDegree i) (𝓝[>] 0) K) ∧
      (∀ {α : Type*} (l : Filter α) (x : α → Fin n → ℝ),
        (∀ j ∈ G.regulators i, Tendsto (fun a ↦ G.scaledInput i j (x a)) l atTop) →
        Tendsto (fun a ↦ G.prodReg i (x a)) l (𝓝 1) ∧
          Tendsto (fun a ↦ G.bcwReg i (x a)) l (𝓝 1)) ∧
      (∀ {α : Type*} (l : Filter α) (x : α → Fin n → ℝ),
        (∀ j ∈ G.regulators i, Tendsto (fun a ↦ G.scaledInput i j (x a)) l atBot) →
        Tendsto (fun a ↦ G.prodReg i (x a)) l (𝓝 0) ∧
          Tendsto (fun a ↦ G.bcwReg i (x a)) l (𝓝 0)) :=
  ⟨fun _ hx ↦ ⟨G.prodReg_at_criticalPoint hx, G.bcwReg_at_criticalPoint hm hlam hx⟩,
    fun _ hK ↦ ⟨G.tendstoUniformlyOn_prodReg_nhdsGT_zero hK i,
      G.tendstoUniformlyOn_bcwReg_nhdsGT_zero hK hm⟩,
    fun _ _ hu ↦ ⟨G.tendsto_prodReg_of_tendsto_atTop hu,
      G.tendsto_bcwReg_of_tendsto_atTop hm hlam hu⟩,
    fun _ _ hu ↦ ⟨G.tendsto_prodReg_of_tendsto_atBot hm hu,
      G.tendsto_bcwReg_of_tendsto_atBot hm hlam hu⟩⟩

end RegulatoryNetwork

end ThreePointMatching

/-! ### 2. Exact Algebraic Discrepancy Identity and Ratio Form (§4.2) -/

section AlgebraicDiscrepancy

/-- Collection `𝒯_s` of proper non-empty subsets of a finite set `s`. -/
@[nolint defsWithUnderscore]
noncomputable def properNonemptySubsets {ι : Type*} (s : Finset ι) : Finset (Finset ι) := by
  classical exact s.powerset.filter fun T ↦ T.Nonempty ∧ T ≠ s

lemma properNonemptySubsets_def {ι : Type*} (s : Finset ι) :
    properNonemptySubsets s =
      let _ := Classical.decEq ι
      s.powerset.filter fun T ↦ T.Nonempty ∧ T ≠ s := by
  classical rfl

@[simp, grind =]
theorem mem_properNonemptySubsets_iff {ι : Type*} {s T : Finset ι} :
    T ∈ properNonemptySubsets s ↔ T ⊆ s ∧ T.Nonempty ∧ T ≠ s := by
  classical simp [properNonemptySubsets, Finset.mem_powerset]

private theorem powerset_eq_insert_empty_insert_self {ι : Type*} (s : Finset ι) :
    let _ := Classical.decEq ι
    s.powerset = insert ∅ (insert s (properNonemptySubsets s)) := by
  classical
  ext T
  simp only [Finset.mem_powerset, Finset.mem_insert, mem_properNonemptySubsets_iff]
  constructor
  · intro hT
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · by_cases hTs : T = s
      · exact Or.inr (Or.inl hTs)
      · exact Or.inr (Or.inr ⟨hT, hne, hTs⟩)
  · rintro (rfl | rfl | ⟨hT, -⟩)
    · exact Finset.empty_subset s
    · exact Finset.Subset.rfl
    · exact hT

/-- For any nonempty finite set `s`, `|𝒯_s| + 2 = 2 ^ |s|`. -/
theorem card_properNonemptySubsets_add_two {ι : Type*} {s : Finset ι} (hs : s.Nonempty) :
    (properNonemptySubsets s).card + 2 = 2 ^ s.card := by
  classical
  have hpart := powerset_eq_insert_empty_insert_self s
  have h1 : (∅ : Finset ι) ∉ insert s (properNonemptySubsets s) := by
    simp [hs.ne_empty.symm]
  have h2 : s ∉ properNonemptySubsets s := by simp
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_powerset, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
    at hcard
  exact hcard.symm

/-- For any nonempty finite set `s`, `|𝒯_s| = 2 ^ |s| - 2`. -/
theorem card_properNonemptySubsets {ι : Type*} {s : Finset ι} (hs : s.Nonempty) :
    (properNonemptySubsets s).card = 2 ^ s.card - 2 := by
  have := card_properNonemptySubsets_add_two hs
  omega

/-- Product of sigmoids `∏_{j ∈ s} σ(u_j)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def prodSigmoid {ι : Type*} (s : Finset ι) (u : ι → ℝ) : ℝ :=
  ∏ j ∈ s, Real.sigmoid (u j)

lemma prodSigmoid_def {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    prodSigmoid s u = ∏ j ∈ s, Real.sigmoid (u j) := rfl

private lemma sigmoid_eq_exp_div_one_add_exp (z : ℝ) :
    Real.sigmoid z = Real.exp z / (1 + Real.exp z) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  field_simp [(Real.exp_pos z).ne']
  ring

/-- Exponential-fraction form of the sigmoid product:
`∏_{j ∈ s} σ(u_j) = exp (∑_{j ∈ s} u_j) / ∏_{j ∈ s} (1 + exp (u_j))`. -/
theorem prodSigmoid_eq_exp_div {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    prodSigmoid s u =
      Real.exp (∑ j ∈ s, u j) / ∏ j ∈ s, (1 + Real.exp (u j)) := by
  rw [prodSigmoid_def, Finset.prod_congr rfl fun j _ ↦ sigmoid_eq_exp_div_one_add_exp (u j),
    Finset.prod_div_distrib, Real.exp_sum]

/-- Subset-sum expansion of `∏_{j ∈ s} (1 + exp (u_j))` splitting `∅`, `s`, and `𝒯_s`. -/
theorem prod_one_add_exp_eq_split {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (u : ι → ℝ) :
    (∏ j ∈ s, (1 + Real.exp (u j))) =
      1 + (∑ T ∈ properNonemptySubsets s, Real.exp (∑ j ∈ T, u j)) +
        Real.exp (∑ j ∈ s, u j) := by
  classical
  have h1 : (∅ : Finset ι) ∉ insert s (properNonemptySubsets s) := by
    simp [hs.ne_empty.symm]
  have h2 : s ∉ properNonemptySubsets s := by simp
  calc (∏ j ∈ s, (1 + Real.exp (u j)))
      = ∑ T ∈ s.powerset, ∏ j ∈ T, Real.exp (u j) := Finset.prod_one_add s
    _ = ∑ T ∈ s.powerset, Real.exp (∑ j ∈ T, u j) :=
        Finset.sum_congr rfl fun T _ ↦ (Real.exp_sum T u).symm
    _ = ∑ T ∈ insert ∅ (insert s (properNonemptySubsets s)), Real.exp (∑ j ∈ T, u j) := by
        rw [← powerset_eq_insert_empty_insert_self s]
    _ = 1 + Real.exp (∑ j ∈ s, u j) +
          ∑ T ∈ properNonemptySubsets s, Real.exp (∑ j ∈ T, u j) := by
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_empty, Real.exp_zero, add_assoc]
    _ = 1 + (∑ T ∈ properNonemptySubsets s, Real.exp (∑ j ∈ T, u j)) +
          Real.exp (∑ j ∈ s, u j) := by ring

/-- Explicit rational-exponential form of `σ(U - log(2^m - 1))` for `1 ≤ m`. -/
theorem sigmoid_sub_log_eq_exp_div {m : ℕ} (hm : 1 ≤ m) (U : ℝ) :
    Real.sigmoid (U - Real.log ((2 : ℝ) ^ m - 1)) =
      Real.exp U / (((2 : ℝ) ^ m - 1) + Real.exp U) := by
  have hpos := two_pow_sub_one_pos' hm
  rw [sigmoid_eq_exp_div_one_add_exp, Real.exp_sub, Real.exp_log hpos]
  field_simp [hpos.ne']

/-- Exact algebraic discrepancy identity (`thm:algebraic_identity`) in general exponential
coordinates: for any nonempty finite set `s` and `u : ι → ℝ`, writing `U = ∑_{j ∈ s} u_j` and
`m = |s|`, `∏_{j ∈ s} σ(u_j) - σ(U - log(2^m - 1))` equals
`- (exp U * ∑_{T ∈ 𝒯_s} (exp (∑_{j ∈ T} u_j) - 1)) /`
`((∏_{j ∈ s} (1 + exp u_j)) * ((2^m - 1) + exp U))`. -/
theorem prodSigmoid_sub_bcw_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (u : ι → ℝ) :
    let U := ∑ j ∈ s, u j
    prodSigmoid s u - Real.sigmoid (U - Real.log ((2 : ℝ) ^ s.card - 1)) =
      -(Real.exp U * ∑ T ∈ properNonemptySubsets s, (Real.exp (∑ j ∈ T, u j) - 1)) /
        ((∏ j ∈ s, (1 + Real.exp (u j))) * (((2 : ℝ) ^ s.card - 1) + Real.exp U)) := by
  intro U
  have hm : 1 ≤ s.card := Finset.card_pos.mpr hs
  have hd1 : 0 < ∏ j ∈ s, (1 + Real.exp (u j)) := Finset.prod_pos fun j _ ↦ by positivity
  have hd2 : 0 < ((2 : ℝ) ^ s.card - 1) + Real.exp U := by
    linarith [two_pow_sub_one_pos' hm, Real.exp_pos U]
  rw [prodSigmoid_eq_exp_div, sigmoid_sub_log_eq_exp_div hm U, div_sub_div _ _ hd1.ne' hd2.ne']
  congr 1
  have hsplit := prod_one_add_exp_eq_split hs u
  have hcard : ((properNonemptySubsets s).card : ℝ) = (2 : ℝ) ^ s.card - 2 := by
    have hnat := card_properNonemptySubsets_add_two hs
    have hpow : (2 : ℝ) ^ s.card = ((properNonemptySubsets s).card : ℝ) + 2 := by
      exact_mod_cast hnat.symm
    linarith
  have hsum_sub :
      (∑ T ∈ properNonemptySubsets s, (Real.exp (∑ j ∈ T, u j) - 1)) =
        (∑ T ∈ properNonemptySubsets s, Real.exp (∑ j ∈ T, u j)) - ((2 : ℝ) ^ s.card - 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  rw [hsplit, hsum_sub]
  ring

/-- Ratio identity in exponential coordinates:
`∏_{j ∈ s} σ(u_j) / σ(U - log(2^m - 1)) = ((2^m - 1) + exp U) / ∏_{j ∈ s} (1 + exp u_j)`. -/
theorem prodSigmoid_div_bcw_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (u : ι → ℝ) :
    let U := ∑ j ∈ s, u j
    prodSigmoid s u / Real.sigmoid (U - Real.log ((2 : ℝ) ^ s.card - 1)) =
      (((2 : ℝ) ^ s.card - 1) + Real.exp U) / ∏ j ∈ s, (1 + Real.exp (u j)) := by
  intro U
  have hm : 1 ≤ s.card := Finset.card_pos.mpr hs
  have hd1 : 0 < ∏ j ∈ s, (1 + Real.exp (u j)) := Finset.prod_pos fun j _ ↦ by positivity
  have hd2 : 0 < ((2 : ℝ) ^ s.card - 1) + Real.exp U := by
    linarith [two_pow_sub_one_pos' hm, Real.exp_pos U]
  rw [prodSigmoid_eq_exp_div, sigmoid_sub_log_eq_exp_div hm U, div_div_div_eq]
  dsimp only [U]
  field_simp [hd1.ne', hd2.ne', (Real.exp_pos (∑ j ∈ s, u j)).ne']

namespace RegulatoryNetwork

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- Exact algebraic discrepancy identity (`thm:algebraic_identity`) for `RegulatoryNetwork`: under
unit-magnitude weights `G.IsUnitMagnitude`, `m_i ≥ 1`, and `λ ≠ 0`, setting
`u_j = G.scaledInput i j x` and `U_i = G.lam * G.weightedSum i x`,
`f_i^{prod}(x) - f_i^{wgt,bc}(x)` equals the exact subset-sum ratio over `𝒯_i`. -/
theorem prodReg_sub_bcwReg_eq (hunit : G.IsUnitMagnitude) {i : Fin n} (hm : 1 ≤ G.inDegree i)
    (hlam : G.lam ≠ 0) (x : Fin n → ℝ) :
    let u := fun j ↦ G.scaledInput i j x
    let U := G.lam * G.weightedSum i x
    G.prodReg i x - G.bcwReg i x =
      -(Real.exp U *
          ∑ T ∈ properNonemptySubsets (G.regulators i), (Real.exp (∑ j ∈ T, u j) - 1)) /
        ((∏ j ∈ G.regulators i, (1 + Real.exp (u j))) *
          (((2 : ℝ) ^ G.inDegree i - 1) + Real.exp U)) := by
  have hs : (G.regulators i).Nonempty := Finset.card_pos.mp (by rwa [← inDegree_def])
  have hid := prodSigmoid_sub_bcw_eq hs (fun j ↦ G.scaledInput i j x)
  dsimp only at hid ⊢
  rw [← inDegree_def, ← G.lam_mul_weightedSum_eq_sum_scaledInput i x,
    ← G.bcwReg_eq_sigmoid_sub_log hlam x] at hid
  rw [G.prodReg_eq_prod_sigmoid_scaledInput hunit i x]
  exact hid

/-- Exact ratio identity (`cor:ratio`) for `RegulatoryNetwork`:
`f_i^{prod}(x) / f_i^{wgt,bc}(x) = ((2^{m_i} - 1) + exp (λ S_i(x))) /`
`∏_{j ∈ regulators i} (1 + exp u_j)`. -/
theorem prodReg_div_bcwReg_eq (hunit : G.IsUnitMagnitude) {i : Fin n} (hm : 1 ≤ G.inDegree i)
    (hlam : G.lam ≠ 0) (x : Fin n → ℝ) :
    G.prodReg i x / G.bcwReg i x =
      (((2 : ℝ) ^ G.inDegree i - 1) + Real.exp (G.lam * G.weightedSum i x)) /
        ∏ j ∈ G.regulators i, (1 + Real.exp (G.scaledInput i j x)) := by
  have hs : (G.regulators i).Nonempty := Finset.card_pos.mp (by rwa [← inDegree_def])
  have hid := prodSigmoid_div_bcw_eq hs (fun j ↦ G.scaledInput i j x)
  dsimp only at hid ⊢
  rw [← inDegree_def, ← G.lam_mul_weightedSum_eq_sum_scaledInput i x,
    ← G.bcwReg_eq_sigmoid_sub_log hlam x] at hid
  rw [G.prodReg_eq_prod_sigmoid_scaledInput hunit i x]
  exact hid

/-- At a critical point of gene `i`, the ratio `f_i^{prod} / f_i^{wgt,bc}` equals `1`. -/
theorem prodReg_div_bcwReg_at_criticalPoint {i : Fin n} (hm : 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0)
    {x : Fin n → ℝ} (hx : G.IsCriticalPointAt i x) :
    G.prodReg i x / G.bcwReg i x = 1 := by
  rw [G.prodReg_at_criticalPoint hx, G.bcwReg_at_criticalPoint hm hlam hx, div_self (by positivity)]

/-- Under joint positive saturation `u_j → +∞`, the ratio `f_i^{prod} / f_i^{wgt,bc}` tends to
`1`. -/
theorem tendsto_prodReg_div_bcwReg_of_tendsto_atTop {α : Type*} {l : Filter α} {x : α → Fin n → ℝ}
    {i : Fin n} (hm : 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0)
    (hu : ∀ j ∈ G.regulators i, Tendsto (fun a ↦ G.scaledInput i j (x a)) l atTop) :
    Tendsto (fun a ↦ G.prodReg i (x a) / G.bcwReg i (x a)) l (𝓝 1) := by
  have h := ((G.tendsto_prodReg_of_tendsto_atTop hu).div
    (G.tendsto_bcwReg_of_tendsto_atTop hm hlam hu) one_ne_zero).congr fun _ ↦ rfl
  rwa [div_one] at h

/-- Under joint negative saturation `u_j → -∞`, the ratio `f_i^{prod} / f_i^{wgt,bc}` tends to
`2^{m_i} - 1`. -/
theorem tendsto_prodReg_div_bcwReg_of_tendsto_atBot {α : Type*} {l : Filter α} {x : α → Fin n → ℝ}
    (hunit : G.IsUnitMagnitude) {i : Fin n} (hm : 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0)
    (hu : ∀ j ∈ G.regulators i, Tendsto (fun a ↦ G.scaledInput i j (x a)) l atBot) :
    Tendsto (fun a ↦ G.prodReg i (x a) / G.bcwReg i (x a)) l (𝓝 ((2 : ℝ) ^ G.inDegree i - 1)) := by
  have hs : (G.regulators i).Nonempty := Finset.card_pos.mp (by rwa [← inDegree_def])
  have hsum := tendsto_sum_atBot_of_nonempty' hs hu
  have hexpU : Tendsto (fun a ↦ Real.exp (G.lam * G.weightedSum i (x a))) l (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp hsum).congr fun a ↦ by
      rw [Function.comp_apply, ← G.lam_mul_weightedSum_eq_sum_scaledInput i (x a)]
  have hnum : Tendsto
      (fun a ↦ ((2 : ℝ) ^ G.inDegree i - 1) + Real.exp (G.lam * G.weightedSum i (x a)))
      l (𝓝 ((2 : ℝ) ^ G.inDegree i - 1)) := by
    simpa using tendsto_const_nhds.add hexpU
  have hfac : ∀ j ∈ G.regulators i,
      Tendsto (fun a ↦ 1 + Real.exp (G.scaledInput i j (x a))) l (𝓝 1) := fun j hj ↦ by
    simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp (hu j hj))
  have hden : Tendsto (fun a ↦ ∏ j ∈ G.regulators i, (1 + Real.exp (G.scaledInput i j (x a))))
      l (𝓝 1) := by
    classical
    have hind : ∀ s : Finset (Fin n), (∀ j ∈ s, j ∈ G.regulators i) →
        Tendsto (fun a ↦ ∏ j ∈ s, (1 + Real.exp (G.scaledInput i j (x a)))) l (𝓝 1) := by
      intro s hsub
      induction s using Finset.induction with
      | empty => simpa using tendsto_const_nhds (x := (1 : ℝ))
      | insert j t hjt ih =>
        simp only [Finset.prod_insert hjt]
        simpa using (hfac j (hsub j (Finset.mem_insert_self _ _))).mul
          (ih fun k hk ↦ hsub k (Finset.mem_insert_of_mem hk))
    exact hind (G.regulators i) fun _ h ↦ h
  simpa using (hnum.div hden one_ne_zero).congr fun a ↦
    (G.prodReg_div_bcwReg_eq hunit hm hlam (x a)).symm

end RegulatoryNetwork

end AlgebraicDiscrepancy

/-! ### 3. Discrepancy Vanishing Set, Analytic Submanifold, and Orthant Exclusion (§4.2) -/

section VanishingSet

/-- Inner discrepancy sum `Φ_s(u) = ∑_{T ∈ 𝒯_s} (exp (∑_{j ∈ T} u_j) - 1)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discrepancyPhi {ι : Type*} (s : Finset ι) (u : ι → ℝ) : ℝ :=
  ∑ T ∈ properNonemptySubsets s, (Real.exp (∑ j ∈ T, u j) - 1)

lemma discrepancyPhi_def {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    discrepancyPhi s u = ∑ T ∈ properNonemptySubsets s, (Real.exp (∑ j ∈ T, u j) - 1) := rfl

/-- Vector-space specialization `Φ_m : ℝ^m → ℝ` on `Fin m → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discrepancyPhiVec (m : ℕ) (u : Fin m → ℝ) : ℝ :=
  discrepancyPhi Finset.univ u

lemma discrepancyPhiVec_def (m : ℕ) (u : Fin m → ℝ) :
    discrepancyPhiVec m u = discrepancyPhi Finset.univ u := rfl

/-- Vanishing characterization (`cor:vanishing`): `f_i^{prod}(x) = f_i^{wgt,bc}(x)` if and only if
`discrepancyPhi (G.regulators i) (fun j ↦ G.scaledInput i j x) = 0`. -/
theorem RegulatoryNetwork.prodReg_eq_bcwReg_iff_discrepancyPhi_eq_zero {n : ℕ}
    (G : RegulatoryNetwork n) (hunit : G.IsUnitMagnitude) {i : Fin n} (hm : 1 ≤ G.inDegree i)
    (hlam : G.lam ≠ 0) (x : Fin n → ℝ) :
    G.prodReg i x = G.bcwReg i x ↔
      discrepancyPhi (G.regulators i) (fun j ↦ G.scaledInput i j x) = 0 := by
  rw [← sub_eq_zero, G.prodReg_sub_bcwReg_eq hunit hm hlam x, ← discrepancyPhi_def]
  have hd : 0 < (∏ j ∈ G.regulators i, (1 + Real.exp (G.scaledInput i j x))) *
      (((2 : ℝ) ^ G.inDegree i - 1) + Real.exp (G.lam * G.weightedSum i x)) := by
    refine mul_pos (Finset.prod_pos fun _ _ ↦ by positivity) ?_
    linarith [two_pow_sub_one_pos' hm, Real.exp_pos (G.lam * G.weightedSum i x)]
  rw [div_eq_zero_iff, or_iff_left hd.ne', neg_eq_zero, mul_eq_zero,
    or_iff_right (Real.exp_ne_zero _)]

/-- At `u = 0`, every summand of `discrepancyPhi s 0` vanishes, hence `discrepancyPhi s 0 = 0`. -/
@[simp, grind =]
theorem discrepancyPhi_zero {ι : Type*} (s : Finset ι) : discrepancyPhi s 0 = 0 := by
  rw [discrepancyPhi_def]
  exact Finset.sum_eq_zero fun T _ ↦ by simp

/-- At `u = 0` in `Fin m → ℝ`, `discrepancyPhiVec m 0 = 0`. -/
@[simp, grind =]
theorem discrepancyPhiVec_zero (m : ℕ) : discrepancyPhiVec m 0 = 0 := discrepancyPhi_zero _

/-- Uniqueness of the term-by-term zero configuration (`cor:vanishing`(i)): when `|s| ≥ 2`, every
summand `exp (u_T) - 1` vanishes simultaneously if and only if `u_j = 0` for all `j ∈ s`. -/
theorem discrepancyPhi_eq_zero_forall_iff {ι : Type*} {s : Finset ι} (hm : 2 ≤ s.card)
    (u : ι → ℝ) :
    (∀ T ∈ properNonemptySubsets s, Real.exp (∑ j ∈ T, u j) - 1 = 0) ↔
      ∀ j ∈ s, u j = 0 := by
  constructor
  · intro h j hj
    have hsing : {j} ∈ properNonemptySubsets s := by
      refine mem_properNonemptySubsets_iff.mpr ⟨Finset.singleton_subset_iff.mpr hj,
        Finset.singleton_nonempty j, fun heq ↦ ?_⟩
      have hcard := congrArg Finset.card heq
      rw [Finset.card_singleton] at hcard
      omega
    have hterm := h {j} hsing
    rw [Finset.sum_singleton, sub_eq_zero, Real.exp_eq_one_iff] at hterm
    exact hterm
  · intro hu T _
    rw [Finset.sum_eq_zero fun j hj ↦ hu j ((mem_properNonemptySubsets_iff.mp ‹_›).1 hj),
      Real.exp_zero, sub_self]

private lemma singleton_mem_properNonemptySubsets {ι : Type*}
    {s : Finset ι} (hm : 2 ≤ s.card) {j₀ : ι} (hj₀ : j₀ ∈ s) :
    {j₀} ∈ properNonemptySubsets s := by
  refine mem_properNonemptySubsets_iff.mpr ⟨Finset.singleton_subset_iff.mpr hj₀,
    Finset.singleton_nonempty j₀, fun heq ↦ ?_⟩
  have hcard := congrArg Finset.card heq
  rw [Finset.card_singleton] at hcard
  omega

/-- Nonnegative-orthant exclusion (`cor:vanishing`): for `|s| ≥ 2`, if `u_j ≥ 0` on `s` and `u` is
not identically zero on `s`, then `0 < discrepancyPhi s u` (so `u ∉ {Φ = 0}`). -/
theorem discrepancyPhi_pos_of_nonneg_ne_zero {ι : Type*} {s : Finset ι} (hm : 2 ≤ s.card)
    {u : ι → ℝ} (hnonneg : ∀ j ∈ s, 0 ≤ u j) (hne : ∃ j ∈ s, u j ≠ 0) :
    0 < discrepancyPhi s u := by
  obtain ⟨j₀, hj₀, hj₀ne⟩ := hne
  have hj₀pos : 0 < u j₀ := lt_of_le_of_ne (hnonneg j₀ hj₀) hj₀ne.symm
  have hsing : {j₀} ∈ properNonemptySubsets s := singleton_mem_properNonemptySubsets hm hj₀
  rw [discrepancyPhi_def]
  refine Finset.sum_pos' (fun T hT ↦ ?_) ⟨{j₀}, hsing, ?_⟩
  · have hsum : 0 ≤ ∑ j ∈ T, u j :=
      Finset.sum_nonneg fun j hj ↦ hnonneg j ((mem_properNonemptySubsets_iff.mp hT).1 hj)
    linarith [Real.one_le_exp hsum]
  · rw [Finset.sum_singleton, sub_pos, Real.one_lt_exp_iff]
    exact hj₀pos

/-- Nonpositive-orthant exclusion (`cor:vanishing`): for `|s| ≥ 2`, if `u_j ≤ 0` on `s` and `u` is
not identically zero on `s`, then `discrepancyPhi s u < 0` (so `u ∉ {Φ = 0}`). -/
theorem discrepancyPhi_neg_of_nonpos_ne_zero {ι : Type*} {s : Finset ι} (hm : 2 ≤ s.card)
    {u : ι → ℝ} (hnonpos : ∀ j ∈ s, u j ≤ 0) (hne : ∃ j ∈ s, u j ≠ 0) :
    discrepancyPhi s u < 0 := by
  obtain ⟨j₀, hj₀, hj₀ne⟩ := hne
  have hj₀neg : u j₀ < 0 := lt_of_le_of_ne (hnonpos j₀ hj₀) hj₀ne
  have hsing : {j₀} ∈ properNonemptySubsets s := singleton_mem_properNonemptySubsets hm hj₀
  rw [discrepancyPhi_def]
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos' (fun T hT ↦ ?_) ⟨{j₀}, hsing, ?_⟩
  · have hsum : ∑ j ∈ T, u j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hnonpos j ((mem_properNonemptySubsets_iff.mp hT).1 hj)
    have hexp : Real.exp (∑ j ∈ T, u j) ≤ 1 := Real.exp_le_one_iff.mpr hsum
    linarith
  · rw [Finset.sum_singleton, neg_sub, sub_pos, Real.exp_lt_one_iff]
    exact hj₀neg

/-- Real analyticity (`C^ω`) of `discrepancyPhiVec m` everywhere on `ℝ^m`. -/
theorem contDiff_discrepancyPhiVec (m : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (discrepancyPhiVec m) := by
  have hfun : discrepancyPhiVec m = fun u : Fin m → ℝ ↦
      ∑ T ∈ properNonemptySubsets (Finset.univ : Finset (Fin m)),
        (Real.exp (∑ j ∈ T, u j) - 1) := rfl
  rw [hfun]
  exact ContDiff.sum fun T _ ↦
    ((Real.contDiff_exp.of_le le_top).comp
      (ContDiff.sum fun j _ ↦ contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j)).sub contDiff_const

/-- Explicit Fréchet derivative of `discrepancyPhiVec m` at `u : Fin m → ℝ`. -/
theorem hasFDerivAt_discrepancyPhiVec (m : ℕ) (u : Fin m → ℝ) :
    HasFDerivAt (discrepancyPhiVec m)
      (∑ T ∈ properNonemptySubsets (Finset.univ : Finset (Fin m)),
        Real.exp (∑ j ∈ T, u j) •
          ∑ j ∈ T, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) u := by
  have hterm : ∀ T ∈ properNonemptySubsets (Finset.univ : Finset (Fin m)),
      HasFDerivAt (fun v : Fin m → ℝ ↦ Real.exp (∑ j ∈ T, v j) - 1)
        (Real.exp (∑ j ∈ T, u j) •
          ∑ j ∈ T, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) u := by
    intro T _
    have hsum : HasFDerivAt (fun v : Fin m → ℝ ↦ ∑ j ∈ T, v j)
        (∑ j ∈ T, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) u :=
      HasFDerivAt.fun_sum fun j _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt
    exact (((Real.hasDerivAt_exp (∑ j ∈ T, u j)).comp_hasFDerivAt u hsum).sub_const 1).congr_fderiv
      rfl
  exact HasFDerivAt.fun_sum hterm

/-- Partial derivative formula `∂_{u_l} Φ_m(u) = ∑_{T ∈ 𝒯, l ∈ T} exp(u_T)` and strict
positivity everywhere on `ℝ^m` whenever `m ≥ 2`. -/
theorem fderiv_discrepancyPhiVec_apply_single {m : ℕ} (hm : 2 ≤ m) (u : Fin m → ℝ) (l : Fin m) :
    (fderiv ℝ (discrepancyPhiVec m) u) (Pi.single l 1) =
        (∑ T ∈ properNonemptySubsets (Finset.univ : Finset (Fin m)),
          if l ∈ T then Real.exp (∑ j ∈ T, u j) else 0) ∧
      0 < (fderiv ℝ (discrepancyPhiVec m) u) (Pi.single l 1) := by
  classical
  have hfd := (hasFDerivAt_discrepancyPhiVec m u).fderiv
  have heval : (fderiv ℝ (discrepancyPhiVec m) u) (Pi.single l 1) =
      ∑ T ∈ properNonemptySubsets (Finset.univ : Finset (Fin m)),
        if l ∈ T then Real.exp (∑ j ∈ T, u j) else 0 := by
    rw [hfd]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hind : (∑ j ∈ T, (Pi.single l (1 : ℝ) : Fin m → ℝ) j) = if l ∈ T then 1 else 0 := by
      split_ifs with hlT
      · rw [Finset.sum_eq_single l]
        · simp
        · intro j _ hjl; simp [Pi.single_eq_of_ne hjl]
        · intro h; exact absurd hlT h
      · exact Finset.sum_eq_zero fun j hj ↦
          Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun hjl : j = l ↦ hlT (hjl ▸ hj)) 1
    rw [hind]
    split_ifs <;> ring
  have hsing : {l} ∈ properNonemptySubsets (Finset.univ : Finset (Fin m)) := by
    refine mem_properNonemptySubsets_iff.mpr ⟨Finset.subset_univ _, Finset.singleton_nonempty l,
      fun heq ↦ ?_⟩
    have hcard := congrArg Finset.card heq
    rw [Finset.card_singleton, Finset.card_fin] at hcard
    omega
  have hpos : 0 < ∑ T ∈ properNonemptySubsets (Finset.univ : Finset (Fin m)),
      if l ∈ T then Real.exp (∑ j ∈ T, u j) else 0 := by
    refine Finset.sum_pos' (fun T _ ↦ by split_ifs <;> positivity)
      ⟨{l}, hsing, by
        simp only [Finset.mem_singleton, ↓reduceIte, Finset.sum_singleton]
        positivity⟩
  exact ⟨heval, heval ▸ hpos⟩

/-- Global regularity of `0` (`cor:vanishing`): for `m ≥ 2`, `0` is a regular value of
`discrepancyPhiVec m : ℝ^m → ℝ` everywhere on `ℝ^m`. -/
theorem isRegularValue_discrepancyPhiVec_zero {m : ℕ} (hm : 2 ≤ m) :
    TauCeti.IsRegularValue 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, ℝ) (discrepancyPhiVec m) 0 := by
  rw [TauCeti.isRegularValue_iff]
  intro u _
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
  have hne : fderiv ℝ (discrepancyPhiVec m) u ≠ 0 := by
    intro h0
    have ⟨_, hpos⟩ := fderiv_discrepancyPhiVec_apply_single hm u ⟨0, by omega⟩
    rw [h0] at hpos
    simp at hpos
  exact LinearMap.surjective_iff_ne_zero.mpr (fun hlin ↦ hne (ContinuousLinearMap.coe_inj.mp hlin))

/-- Manifold and real-analytic submanifold theorem (`cor:vanishing`): for `m ≥ 2`, the vanishing
set `{u ∈ ℝ^m | Φ_m(u) = 0}` is an embedded `(m - 1)`-dimensional `C^ω` manifold (with `C^ω`
smooth embedding of its subtype) and a `(m - 1)`-dimensional real-analytic submanifold of `ℝ^m`. -/
theorem isAnalyticSubmanifold_discrepancyPhiVec_zero {m : ℕ} (hm : 2 ≤ m) :
    TauCeti.IsAnalyticSubmanifold (m - 1) {u : Fin m → ℝ | discrepancyPhiVec m u = 0} ∧
      ∃ C : ChartedSpace (Fin (m - 1) → ℝ) {u : Fin m → ℝ // discrepancyPhiVec m u = 0},
        let _ := C
        IsManifold 𝓘(ℝ, Fin (m - 1) → ℝ) ω {u : Fin m → ℝ // discrepancyPhiVec m u = 0} ∧
          Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (m - 1) → ℝ) 𝓘(ℝ, Fin m → ℝ) ω
            (Subtype.val : {u : Fin m → ℝ // discrepancyPhiVec m u = 0} → Fin m → ℝ) := by
  have hcont : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, ℝ) ω (discrepancyPhiVec m) :=
    (contDiff_discrepancyPhiVec m).contMDiff
  have hfm : ∀ u, discrepancyPhiVec m u = 0 →
      ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, ℝ) ω (discrepancyPhiVec m) u :=
    fun u _ ↦ hcont.contMDiffAt
  have hreg := isRegularValue_discrepancyPhiVec_zero hm
  have hdim : Module.finrank ℝ (Fin m → ℝ) - Module.finrank ℝ ℝ = m - 1 := by simp
  let instC : ChartedSpace (Fin (m - 1) → ℝ) {u : Fin m → ℝ // discrepancyPhiVec m u = 0} :=
    TauCeti.regularLevelChartedSpace (fun u hu ↦ (hfm u hu).of_le (by simp)) hreg hdim
  have hman : IsManifold 𝓘(ℝ, Fin (m - 1) → ℝ) ω
      {u : Fin m → ℝ // discrepancyPhiVec m u = 0} :=
    TauCeti.isManifold_regularLevel (by simp) hfm hreg hdim
  have hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (m - 1) → ℝ) 𝓘(ℝ, Fin m → ℝ) ω
      (Subtype.val : {u : Fin m → ℝ // discrepancyPhiVec m u = 0} → Fin m → ℝ) :=
    TauCeti.isSmoothEmbedding_coe_regularLevel (by simp) hfm hreg hdim
  have hne : Nonempty {u : Fin m → ℝ // discrepancyPhiVec m u = 0} :=
    ⟨⟨0, discrepancyPhiVec_zero m⟩⟩
  have hsub : TauCeti.IsAnalyticSubmanifold (m - 1)
      {u : Fin m → ℝ | discrepancyPhiVec m u = 0} := by
    rw [← TauCeti.isMAnalyticSubmanifold_model_refl_iff]
    simpa only [Subtype.range_coe_subtype] using hemb.isMAnalyticSubmanifold_range
      (ContinuousLinearEquiv.refl ℝ (Fin (m - 1) → ℝ))
      (ContinuousLinearEquiv.refl ℝ (Fin m → ℝ))
  exact ⟨hsub, instC, hman, hemb⟩

/-- Counterexample to literal Corollary 3(ii) (`journal_paper.tex:1459–1461`): when `m ≥ 2`, `Φ_m`
does NOT tend to `0` under joint positive saturation `u_j → +∞`; along the diagonal `u_j = t`,
`Φ_m(t, …, t) → +∞`. -/
theorem discrepancyPhiVec_atTop_counterexample {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun t : ℝ ↦ discrepancyPhiVec m (fun _ ↦ t)) atTop atTop ∧
      ¬ Tendsto (fun t : ℝ ↦ discrepancyPhiVec m (fun _ ↦ t)) atTop (𝓝 0) := by
  let j₀ : Fin m := ⟨0, by omega⟩
  have hsing : {j₀} ∈ properNonemptySubsets (Finset.univ : Finset (Fin m)) := by
    refine mem_properNonemptySubsets_iff.mpr ⟨Finset.subset_univ _, Finset.singleton_nonempty j₀,
      fun heq ↦ ?_⟩
    have hcard := congrArg Finset.card heq
    rw [Finset.card_singleton, Finset.card_fin] at hcard
    omega
  have hge : ∀ t : ℝ, 0 ≤ t → Real.exp t - 1 ≤ discrepancyPhiVec m (fun _ ↦ t) := fun t ht ↦ by
    rw [discrepancyPhiVec_def, discrepancyPhi_def]
    refine Finset.single_le_sum (fun T _ ↦ ?_) hsing |>.trans_eq' (by simp)
    have hnonneg : 0 ≤ ∑ _j ∈ T, t := Finset.sum_nonneg fun _ _ ↦ ht
    linarith [Real.one_le_exp hnonneg]
  have htop : Tendsto (fun t : ℝ ↦ discrepancyPhiVec m (fun _ ↦ t)) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun t ht ↦ hge t ht)
      (Real.tendsto_exp_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  refine ⟨htop, fun h0 ↦ ?_⟩
  exact absurd htop (not_tendsto_atTop_of_tendsto_nhds h0)

private lemma tendsto_finset_sum_nhds' {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ j ∈ s, Tendsto (f j) l (𝓝 (g j))) :
    Tendsto (fun a ↦ ∑ j ∈ s, f j a) l (𝓝 (∑ j ∈ s, g j)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds (x := (0 : ℝ))
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Counterexample to literal Corollary 3(iii) (`journal_paper.tex:1462–1463`): when `m ≥ 2`, `Φ_m`
does NOT tend to `0` under joint negative saturation `u_j → -∞`; along `u_j = t`,
`Φ_m(t, …, t) → -(2^m - 2) < 0`. -/
theorem discrepancyPhiVec_atBot_counterexample {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun t : ℝ ↦ discrepancyPhiVec m (fun _ ↦ t)) atBot (𝓝 (-((2 : ℝ) ^ m - 2))) ∧
      -((2 : ℝ) ^ m - 2) < 0 ∧
      ¬ Tendsto (fun t : ℝ ↦ discrepancyPhiVec m (fun _ ↦ t)) atBot (𝓝 0) := by
  have hterm : ∀ T ∈ properNonemptySubsets (Finset.univ : Finset (Fin m)),
      Tendsto (fun t : ℝ ↦ Real.exp (∑ _j ∈ T, t) - 1) atBot (𝓝 (-1)) := by
    intro T hT
    have hTne : T.Nonempty := (mem_properNonemptySubsets_iff.mp hT).2.1
    have hsum : Tendsto (fun t : ℝ ↦ ∑ _j ∈ T, t) atBot atBot := by
      have hcard : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hTne
      refine (tendsto_id.const_mul_atBot hcard).congr fun t ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]; rfl
    simpa using (Real.tendsto_exp_atBot.comp hsum).sub_const 1
  have hsum : Tendsto (fun t : ℝ ↦ discrepancyPhiVec m (fun _ ↦ t)) atBot
      (𝓝 (∑ _T ∈ properNonemptySubsets (Finset.univ : Finset (Fin m)), (-1 : ℝ))) := by
    rw [funext fun t ↦ discrepancyPhiVec_def m (fun _ ↦ t)]
    exact tendsto_finset_sum_nhds' _ hterm
  have hcard : (properNonemptySubsets (Finset.univ : Finset (Fin m))).card = 2 ^ m - 2 := by
    have hs := card_properNonemptySubsets (s := (Finset.univ : Finset (Fin m)))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    simpa [Finset.card_fin] using hs
  have hpow : (2 : ℝ) ^ m ≥ 4 := by
    calc (2 : ℝ) ^ m ≥ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hm
      _ = 4 := by norm_num
  have hlim : (∑ _T ∈ properNonemptySubsets (Finset.univ : Finset (Fin m)), (-1 : ℝ)) =
      -((2 : ℝ) ^ m - 2) := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_neg_one]
    have hcast : ((2 ^ m - 2 : ℕ) : ℝ) = (2 : ℝ) ^ m - 2 := by
      have h2m : 2 ≤ 2 ^ m := by
        calc 2 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      rw [Nat.cast_sub h2m]; push_cast; rfl
    rw [hcast]
  rw [hlim] at hsum
  have hneg : -((2 : ℝ) ^ m - 2) < 0 := by linarith
  refine ⟨hsum, hneg, fun h0 ↦ hneg.ne (tendsto_nhds_unique hsum h0)⟩

/-- General joint positive-saturation behavior of `Φ_s` (Corollary 3(ii),
`journal_paper.tex:1459–1461`): whenever `|s| ≥ 2` and `u_j → +∞` for every `j ∈ s`, `Φ_s(u)`
diverges to `+∞` (and does not tend to `0` when the filter is nontrivial). -/
theorem discrepancyPhi_tendsto_atTop {α ι : Type*} {l : Filter α} {s : Finset ι}
    (hm : 2 ≤ s.card) (u : α → ι → ℝ) (hu : ∀ j ∈ s, Tendsto (fun a ↦ u a j) l atTop) :
    Tendsto (fun a ↦ discrepancyPhi s (u a)) l atTop := by
  classical
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hsing : {j₀} ∈ properNonemptySubsets s := singleton_mem_properNonemptySubsets hm hj₀
  have hev : ∀ᶠ a in l, ∀ j ∈ s, 0 ≤ u a j := by
    have hind : ∀ t : Finset ι, (∀ j ∈ t, j ∈ s) → ∀ᶠ a in l, ∀ j ∈ t, 0 ≤ u a j := by
      intro t ht
      induction t using Finset.induction with
      | empty => exact Eventually.of_forall fun _ _ h ↦ by simp at h
      | insert a t hat ih =>
        have ha := (hu a (ht a (Finset.mem_insert_self a t))).eventually (eventually_ge_atTop 0)
        have ht' := ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)
        filter_upwards [ha, ht'] with x hxa hxt j hj
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact hxa
        · exact hxt j hjt
    exact hind s fun _ h ↦ h
  have hle : ∀ᶠ a in l, Real.exp (u a j₀) - 1 ≤ discrepancyPhi s (u a) := by
    filter_upwards [hev] with a ha
    rw [discrepancyPhi_def]
    refine Finset.single_le_sum (fun T hT ↦ ?_) hsing |>.trans_eq' (by simp)
    have hnonneg : 0 ≤ ∑ j ∈ T, u a j :=
      Finset.sum_nonneg fun j hj ↦ ha j ((mem_properNonemptySubsets_iff.mp hT).1 hj)
    linarith [Real.one_le_exp hnonneg]
  exact tendsto_atTop_mono' l hle
    ((Real.tendsto_exp_atTop.comp (hu j₀ hj₀)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))

/-- General joint negative-saturation behavior of `Φ_s` (Corollary 3(iii),
`journal_paper.tex:1462–1463`): whenever `|s| ≥ 2` and `u_j → -∞` for every `j ∈ s`, `Φ_s(u)`
converges to `-(2^{|s|} - 2) < 0`. -/
theorem discrepancyPhi_tendsto_atBot {α ι : Type*} {l : Filter α} {s : Finset ι}
    (hm : 2 ≤ s.card) (u : α → ι → ℝ) (hu : ∀ j ∈ s, Tendsto (fun a ↦ u a j) l atBot) :
    Tendsto (fun a ↦ discrepancyPhi s (u a)) l (𝓝 (-((2 : ℝ) ^ s.card - 2))) ∧
      -((2 : ℝ) ^ s.card - 2) < 0 := by
  classical
  have hterm : ∀ T ∈ properNonemptySubsets s,
      Tendsto (fun a ↦ Real.exp (∑ j ∈ T, u a j) - 1) l (𝓝 (-1)) := by
    intro T hT
    obtain ⟨hsub, hne, _⟩ := mem_properNonemptySubsets_iff.mp hT
    have hsum : Tendsto (fun a ↦ ∑ j ∈ T, u a j) l atBot :=
      tendsto_sum_atBot_of_nonempty' hne fun j hj ↦ hu j (hsub hj)
    simpa using (Real.tendsto_exp_atBot.comp hsum).sub_const 1
  have hsum : Tendsto (fun a ↦ discrepancyPhi s (u a)) l
      (𝓝 (∑ _T ∈ properNonemptySubsets s, (-1 : ℝ))) := by
    simp_rw [discrepancyPhi_def]
    exact tendsto_finset_sum_nhds' _ hterm
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hcard : (properNonemptySubsets s).card = 2 ^ s.card - 2 := card_properNonemptySubsets hsne
  have hpow : (2 : ℝ) ^ s.card ≥ 4 := by
    calc (2 : ℝ) ^ s.card ≥ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hm
      _ = 4 := by norm_num
  have hlim : (∑ _T ∈ properNonemptySubsets s, (-1 : ℝ)) = -((2 : ℝ) ^ s.card - 2) := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_neg_one]
    have hcast : ((2 ^ s.card - 2 : ℕ) : ℝ) = (2 : ℝ) ^ s.card - 2 := by
      have h2m : 2 ≤ 2 ^ s.card := by
        calc 2 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ s.card := Nat.pow_le_pow_right (by norm_num) hm
      rw [Nat.cast_sub h2m]; push_cast; rfl
    rw [hcast]
  rw [hlim] at hsum
  exact ⟨hsum, by linarith⟩

/-- Repaired Corollary 3(ii) (`journal_paper.tex:1459–1461`): under joint positive saturation
`u_j → +∞`, the regulatory discrepancy `f_i^{prod} - f_i^{wgt,bc}` tends to `0`. -/
theorem RegulatoryNetwork.tendsto_prodReg_sub_bcwReg_of_tendsto_atTop {n : ℕ} {α : Type*}
    {l : Filter α} (G : RegulatoryNetwork n) {i : Fin n} (hm : 1 ≤ G.inDegree i)
    (hlam : G.lam ≠ 0) (x : α → Fin n → ℝ)
    (hu : ∀ j ∈ G.regulators i, Tendsto (fun a ↦ G.scaledInput i j (x a)) l atTop) :
    Tendsto (fun a ↦ G.prodReg i (x a) - G.bcwReg i (x a)) l (𝓝 0) := by
  simpa using (G.tendsto_prodReg_of_tendsto_atTop hu).sub
    (G.tendsto_bcwReg_of_tendsto_atTop hm hlam hu)

/-- Repaired Corollary 3(iii) (`journal_paper.tex:1462–1463`): under joint negative saturation
`u_j → -∞`, the regulatory discrepancy `f_i^{prod} - f_i^{wgt,bc}` tends to `0`. -/
theorem RegulatoryNetwork.tendsto_prodReg_sub_bcwReg_of_tendsto_atBot {n : ℕ} {α : Type*}
    {l : Filter α} (G : RegulatoryNetwork n) {i : Fin n} (hm : 1 ≤ G.inDegree i)
    (hlam : G.lam ≠ 0) (x : α → Fin n → ℝ)
    (hu : ∀ j ∈ G.regulators i, Tendsto (fun a ↦ G.scaledInput i j (x a)) l atBot) :
    Tendsto (fun a ↦ G.prodReg i (x a) - G.bcwReg i (x a)) l (𝓝 0) := by
  simpa using (G.tendsto_prodReg_of_tendsto_atBot hm hu).sub
    (G.tendsto_bcwReg_of_tendsto_atBot hm hlam hu)

end VanishingSet

end Papers.arxiv_2606_04709

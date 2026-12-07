module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Vocabulary-size-independent Convergence
   of Discrete Diffusion Models: adjoint equations induce the right space", arXiv:2605.17232
   (v5), https://arxiv.org/abs/2605.17232v5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17232.MainTheorem
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Unified Specialized IPM Convergence Bounds for Discrete Diffusion

Unified integral probability metric (IPM) convergence bounds and specialized instances for
time-inhomogeneous masked and uniform score-based discrete diffusion on `Fin d → S`, formalized
for `arXiv:2605.17232v5` under standard Lean axioms.

## Main definitions

* `Table 2` (`main.tex:307-325`): `supBallClass`, `coordMarginal`, `perPosTestClass`,
  `perPosUnionTestClass`, `blockMarginal`, `blockTestClass`, `kGramTestClass`,
  `boundedLipschitzClass`, `hammingLipschitzClass`, `lipschitzOneClass`, `rkhsUnitBall`.

## Main results

* `Theorem 3.1` (`main.tex:276-326`, Cases 1 and 2(b)): `ipmDist_masked_le`, `ipmDist_uniform_le`,
  `ipmDist_masked_of_osc_le`, `ipmDist_uniform_of_osc_le`, `exists_norm_le_of_fintype`.
* `Table 2` (`main.tex:307-325`): `wassersteinEDist_toReal_eq_ipmDist`, `rkhs_mmd_eq_ipmDist`, and
  the specialized masked and uniform convergence bounds across Rows 1–8. Both the half-unit
  sup-ball (`R = 1 / 2`, `C_Ψ = 1 / 2`) and unit sup-ball (`R = 1`, `C_Ψ = 1`) conventions are
  proved for Rows 1–3 (see `Papers/arxiv_2605_17232/Errata.lean` and `README.md`).

## References

* `main.tex` (`arXiv:2605.17232v5`).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix ENNReal NNReal
open MeasureTheory Set

/-! ### 1. IPM function classes, marginals, and structural dualities -/

section IPMCarriersAndDualities

/-- Universal finite-state sup-norm boundedness on `Fin d → S`. -/
theorem exists_norm_le_of_fintype {S : Type*} [Fintype S] {d : ℕ} (ψ : (Fin d → S) → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ‖ψ‖ ≤ C := by
  exact ⟨‖ψ‖, norm_nonneg ψ, le_rfl⟩

private lemma norm_le_of_forall_abs_le {Ω : Type*} [Fintype Ω] {ψ : Ω → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x, |ψ x| ≤ R) : ‖ψ‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg hR).mpr fun x ↦ by rw [Real.norm_eq_abs]; exact h x

private lemma exists_osc_of_sup_sub_inf_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {ψ : Ω → ℝ}
    {C : ℝ} (h : Finset.univ.sup' Finset.univ_nonempty ψ -
      Finset.univ.inf' Finset.univ_nonempty ψ ≤ 2 * C) :
    ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C :=
  ⟨Finset.univ.inf' Finset.univ_nonempty ψ, Finset.univ.sup' Finset.univ_nonempty ψ,
    (Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary Ω))).trans
      (Finset.le_sup' _ (Finset.mem_univ (Classical.arbitrary Ω))),
    fun x ↦ ⟨Finset.inf'_le _ (Finset.mem_univ x), Finset.le_sup' _ (Finset.mem_univ x)⟩, h⟩

private lemma isProbDist_pushforward {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (π : Ω → α) {p : Ω → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    ProbabilityTheory.IsProbDist (fun a ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ π x = a), p x) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun a ↦ Finset.sum_nonneg fun x _ ↦ hp.nonneg x, ?_⟩
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), hp.sum_eq_one]

private lemma sum_pushforward_mul_eq {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (π : Ω → α) (p : Ω → ℝ) (f : α → ℝ) :
    (∑ a : α, (∑ x ∈ Finset.univ.filter (fun x ↦ π x = a), p x) * f a) =
      ∑ x : Ω, p x * f (π x) := by
  have hfib (a : α) : (∑ x ∈ Finset.univ.filter (fun x ↦ π x = a), p x) * f a =
      ∑ x ∈ Finset.univ.filter (fun x ↦ π x = a), p x * f (π x) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  simp_rw [hfib]; exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

private lemma ipmDist_pullback_eq {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (π : Ω → α) (p q : Ω → ℝ) (R : ℝ) :
    ipmDist {ψ : Ω → ℝ | ∃ f : α → ℝ, (∀ a, |f a| ≤ R) ∧ ∀ x, ψ x = f (π x)} p q =
      ipmDist {f : α → ℝ | ∀ a, |f a| ≤ R}
        (fun a ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ π x = a), p x)
        (fun a ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ π x = a), q x) := by
  rw [ipmDist_def, ipmDist_def]; congr 1; ext r; constructor
  · rintro ⟨ψ, ⟨f, hf, hψ⟩, rfl⟩; refine ⟨f, hf, ?_⟩; simp_rw [sum_pushforward_mul_eq, hψ]
  · rintro ⟨f, hf, rfl⟩; refine ⟨fun x ↦ f (π x), ⟨f, hf, fun _ ↦ rfl⟩, ?_⟩
    simp_rw [sum_pushforward_mul_eq]

/-- Supremum-ball test-function class `{ψ | ∀ x, |ψ x| ≤ R}`. -/
def supBallClass {S : Type*} {d : ℕ} (R : ℝ) : Set ((Fin d → S) → ℝ) := {ψ | ∀ x, |ψ x| ≤ R}

theorem supBallClass_def {S : Type*} {d : ℕ} (R : ℝ) :
    supBallClass (S := S) (d := d) R = {ψ | ∀ x, |ψ x| ≤ R} := by rfl

@[simp, grind =] theorem mem_supBallClass_iff {S : Type*} {d : ℕ} {R : ℝ} {ψ : (Fin d → S) → ℝ} :
    ψ ∈ supBallClass R ↔ ∀ x, |ψ x| ≤ R := by rfl

/-- Single-coordinate marginal `p^i(v) = ∑_{x : x i = v} p(x)`. -/
def coordMarginal {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (p : (Fin d → S) → ℝ) (i : Fin d) (v : S) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin d → S ↦ x i = v), p x

theorem coordMarginal_def {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (p : (Fin d → S) → ℝ) (i : Fin d) :
    coordMarginal p i = fun v ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ x i = v), p x := by rfl

@[simp, grind =] theorem coordMarginal_apply {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (p : (Fin d → S) → ℝ) (i : Fin d) (v : S) :
    coordMarginal p i v = ∑ x ∈ Finset.univ.filter (fun x ↦ x i = v), p x := by rfl

/-- Every single-coordinate marginal of a probability distribution is a probability distribution. -/
theorem isProbDist_coordMarginal {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    {p : (Fin d → S) → ℝ} (hp : ProbabilityTheory.IsProbDist p) (i : Fin d) :
    ProbabilityTheory.IsProbDist (coordMarginal p i) := by
  exact isProbDist_pushforward (fun x : Fin d → S ↦ x i) hp

/-- Per-position test-function class at coordinate `i : Fin d`. -/
def perPosTestClass (d : ℕ) (S : Type*) (i : Fin d) (R : ℝ) : Set ((Fin d → S) → ℝ) :=
  {ψ | ∃ f : S → ℝ, (∀ v, |f v| ≤ R) ∧ ∀ x, ψ x = f (x i)}

theorem perPosTestClass_def (d : ℕ) (S : Type*) (i : Fin d) (R : ℝ) :
    perPosTestClass d S i R = {ψ | ∃ f : S → ℝ, (∀ v, |f v| ≤ R) ∧ ∀ x, ψ x = f (x i)} := by rfl

@[simp, grind =] theorem mem_perPosTestClass_iff {d : ℕ} {S : Type*} {i : Fin d} {R : ℝ}
    {ψ : (Fin d → S) → ℝ} :
    ψ ∈ perPosTestClass d S i R ↔ ∃ f : S → ℝ, (∀ v, |f v| ≤ R) ∧ ∀ x, ψ x = f (x i) := by rfl

/-- Per-position TV duality `2 * tvDistVec (coordMarginal p i) (coordMarginal q i) =
ipmDist (perPosTestClass d S i 1) p q`. -/
theorem two_mul_tvDistVec_coordMarginal_eq_ipmDist {S : Type*} [Fintype S] [DecidableEq S]
    {d : ℕ} (p q : (Fin d → S) → ℝ) (i : Fin d) :
    2 * ProbabilityTheory.tvDistVec (coordMarginal p i) (coordMarginal q i) =
      ipmDist (perPosTestClass d S i 1) p q := by
  rw [two_mul_tvDistVec_eq_ipmDist, perPosTestClass_def,
    ipmDist_pullback_eq (fun x : Fin d → S ↦ x i) p q 1, ← coordMarginal_def, ← coordMarginal_def]

/-- Union per-position test-function class over all coordinates `i : Fin d`. -/
def perPosUnionTestClass (d : ℕ) (S : Type*) (R : ℝ) : Set ((Fin d → S) → ℝ) :=
  {ψ | ∃ i : Fin d, ψ ∈ perPosTestClass d S i R}

theorem perPosUnionTestClass_def (d : ℕ) (S : Type*) (R : ℝ) :
    perPosUnionTestClass d S R = {ψ | ∃ i : Fin d, ψ ∈ perPosTestClass d S i R} := by rfl

@[simp, grind =] theorem mem_perPosUnionTestClass_iff {d : ℕ} {S : Type*} {R : ℝ}
    {ψ : (Fin d → S) → ℝ} :
    ψ ∈ perPosUnionTestClass d S R ↔ ∃ i : Fin d, ψ ∈ perPosTestClass d S i R := by rfl

private lemma ipmDist_empty_eq_zero {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) :
    ipmDist (∅ : Set (Ω → ℝ)) p q = 0 := by
  simp [ipmDist_def]

/-- Subset/block marginal `p^K(u) = ∑_{x : x|_K = u} p(x)`. -/
def blockMarginal {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (p : (Fin d → S) → ℝ) (K : Finset (Fin d)) (u : K → S) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin d → S ↦ (fun i : K ↦ x i.1) = u), p x

theorem blockMarginal_def {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (p : (Fin d → S) → ℝ) (K : Finset (Fin d)) :
    blockMarginal p K =
      fun u ↦ ∑ x ∈ Finset.univ.filter (fun x : Fin d → S ↦ (fun i : K ↦ x i.1) = u), p x := by rfl

@[simp, grind =] theorem blockMarginal_apply {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (p : (Fin d → S) → ℝ) (K : Finset (Fin d)) (u : K → S) :
    blockMarginal p K u =
      ∑ x ∈ Finset.univ.filter (fun x : Fin d → S ↦ (fun i : K ↦ x i.1) = u), p x := by rfl

/-- Every block marginal of a probability distribution is a probability distribution on `K → S`. -/
theorem isProbDist_blockMarginal {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    {p : (Fin d → S) → ℝ} (hp : ProbabilityTheory.IsProbDist p) (K : Finset (Fin d)) :
    ProbabilityTheory.IsProbDist (blockMarginal p K) := by
  exact isProbDist_pushforward (fun x : Fin d → S ↦ fun i : K ↦ x i.1) hp

/-- Block test-function class depending only on `K : Finset (Fin d)`. -/
def blockTestClass {S : Type*} {d : ℕ} (K : Finset (Fin d)) (R : ℝ) : Set ((Fin d → S) → ℝ) :=
  {ψ | ∃ f : (K → S) → ℝ, (∀ u, |f u| ≤ R) ∧ ∀ x, ψ x = f (fun i : K ↦ x i.1)}

theorem blockTestClass_def {S : Type*} {d : ℕ} (K : Finset (Fin d)) (R : ℝ) :
    blockTestClass (S := S) K R =
      {ψ | ∃ f : (K → S) → ℝ, (∀ u, |f u| ≤ R) ∧ ∀ x, ψ x = f (fun i : K ↦ x i.1)} := by rfl

@[simp, grind =] theorem mem_blockTestClass_iff {S : Type*} {d : ℕ} {K : Finset (Fin d)} {R : ℝ}
    {ψ : (Fin d → S) → ℝ} :
    ψ ∈ blockTestClass K R ↔
      ∃ f : (K → S) → ℝ, (∀ u, |f u| ≤ R) ∧ ∀ x, ψ x = f (fun i : K ↦ x i.1) := by rfl

private lemma two_mul_tvDistVec_blockMarginal_eq_ipmDist {S : Type*} [Fintype S] [DecidableEq S]
    {d : ℕ} (p q : (Fin d → S) → ℝ) (K : Finset (Fin d)) :
    2 * ProbabilityTheory.tvDistVec (blockMarginal p K) (blockMarginal q K) =
      ipmDist (blockTestClass K 1) p q := by
  rw [two_mul_tvDistVec_eq_ipmDist, blockTestClass_def,
    ipmDist_pullback_eq (fun x : Fin d → S ↦ fun i : K ↦ x i.1) p q 1, ← blockMarginal_def,
    ← blockMarginal_def]

/-- `k`-gram test-function class depending on at most `k` coordinates. -/
def kGramTestClass (d k : ℕ) (S : Type*) (R : ℝ) : Set ((Fin d → S) → ℝ) :=
  {ψ | ∃ K : Finset (Fin d), K.card ≤ k ∧ ψ ∈ blockTestClass K R}

theorem kGramTestClass_def (d k : ℕ) (S : Type*) (R : ℝ) :
    kGramTestClass d k S R = {ψ | ∃ K : Finset (Fin d), K.card ≤ k ∧ ψ ∈ blockTestClass K R} := by
  rfl

@[simp, grind =] theorem mem_kGramTestClass_iff {d k : ℕ} {S : Type*} {R : ℝ}
    {ψ : (Fin d → S) → ℝ} :
    ψ ∈ kGramTestClass d k S R ↔ ∃ K : Finset (Fin d), K.card ≤ k ∧ ψ ∈ blockTestClass K R := by rfl

/-- Bounded-Lipschitz class `{ψ | (∀ x, |ψ x| ≤ 1) ∧ LipschitzWith 1 ψ}`. -/
def boundedLipschitzClass {S : Type*} {d : ℕ} [PseudoMetricSpace (Fin d → S)] :
    Set ((Fin d → S) → ℝ) := {ψ | (∀ x, |ψ x| ≤ 1) ∧ LipschitzWith 1 ψ}

theorem boundedLipschitzClass_def {S : Type*} {d : ℕ} [PseudoMetricSpace (Fin d → S)] :
    boundedLipschitzClass (S := S) (d := d) = {ψ | (∀ x, |ψ x| ≤ 1) ∧ LipschitzWith 1 ψ} := by rfl

@[simp, grind =] theorem mem_boundedLipschitzClass_iff {S : Type*} {d : ℕ}
    [PseudoMetricSpace (Fin d → S)] {ψ : (Fin d → S) → ℝ} :
    ψ ∈ boundedLipschitzClass ↔ (∀ x, |ψ x| ≤ 1) ∧ LipschitzWith 1 ψ := by rfl

/-- Uncentered Hamming `1`-Lipschitz class. -/
def hammingLipschitzClass (d : ℕ) (S : Type*) [DecidableEq S] : Set ((Fin d → S) → ℝ) :=
  {ψ | ∀ x y, |ψ x - ψ y| ≤ (hammingDist x y : ℝ)}

theorem hammingLipschitzClass_def (d : ℕ) (S : Type*) [DecidableEq S] :
    hammingLipschitzClass d S = {ψ | ∀ x y, |ψ x - ψ y| ≤ (hammingDist x y : ℝ)} := by rfl

@[simp, grind =] theorem mem_hammingLipschitzClass_iff {d : ℕ} {S : Type*} [DecidableEq S]
    {ψ : (Fin d → S) → ℝ} :
    ψ ∈ hammingLipschitzClass d S ↔ ∀ x y, |ψ x - ψ y| ≤ (hammingDist x y : ℝ) := by rfl

/-- Global oscillation bound `sup ψ - inf ψ ≤ d` for `ψ ∈ hammingLipschitzClass d S`. -/
theorem sup_sub_inf_le_of_mem_hammingLipschitzClass {S : Type*} [Fintype S] [DecidableEq S]
    {d : ℕ} [Nonempty (Fin d → S)] {ψ : (Fin d → S) → ℝ} (hψ : ψ ∈ hammingLipschitzClass d S) :
    Finset.univ.sup' Finset.univ_nonempty ψ - Finset.univ.inf' Finset.univ_nonempty ψ ≤
      (d : ℝ) := by
  rw [sub_le_iff_le_add]; refine Finset.sup'_le _ _ fun x _ ↦ ?_
  rw [← sub_le_iff_le_add']; refine Finset.le_inf' _ _ fun y _ ↦ ?_
  have hhd : (hammingDist x y : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (hammingDist_le_card_fintype (x := x) (y := y)).trans_eq (Fintype.card_fin d)
  linarith [le_abs_self (ψ x - ψ y), hψ x y, hhd]

/-- On an empty product space `Fin d → S`, `ipmDist (hammingLipschitzClass d S) p q = 0`. -/
theorem ipmDist_hammingLipschitzClass_eq_zero_of_isEmpty {S : Type*} [Fintype S] [DecidableEq S]
    {d : ℕ} [IsEmpty (Fin d → S)] (p q : (Fin d → S) → ℝ) :
    ipmDist (hammingLipschitzClass d S) p q = 0 := by
  refine le_antisymm (ipmDist_le ⟨0, fun x _ ↦ isEmptyElim x⟩ p q fun _ _ ↦ by simp) ?_
  rw [ipmDist_def]; exact le_csSup_of_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ by simp [← hr]⟩
    ⟨0, fun x _ ↦ isEmptyElim x, by simp⟩ le_rfl

/-- Uncentered `1`-Lipschitz class `{ψ | LipschitzWith 1 ψ}`. -/
def lipschitzOneClass {S : Type*} {d : ℕ} [PseudoMetricSpace (Fin d → S)] :
    Set ((Fin d → S) → ℝ) := {ψ | LipschitzWith 1 ψ}

theorem lipschitzOneClass_def {S : Type*} {d : ℕ} [PseudoMetricSpace (Fin d → S)] :
    lipschitzOneClass (S := S) (d := d) = {ψ | LipschitzWith 1 ψ} := by rfl

@[simp, grind =] theorem mem_lipschitzOneClass_iff {S : Type*} {d : ℕ}
    [PseudoMetricSpace (Fin d → S)] {ψ : (Fin d → S) → ℝ} :
    ψ ∈ lipschitzOneClass ↔ LipschitzWith 1 ψ := by rfl

/-- Global oscillation bound `sup ψ - inf ψ ≤ Metric.diam Set.univ` for `ψ ∈ lipschitzOneClass`. -/
theorem sup_sub_inf_le_of_mem_lipschitzOneClass {S : Type*} [Fintype S] {d : ℕ}
    [PseudoMetricSpace (Fin d → S)] [Nonempty (Fin d → S)] {ψ : (Fin d → S) → ℝ}
    (hψ : ψ ∈ lipschitzOneClass) :
    Finset.univ.sup' Finset.univ_nonempty ψ - Finset.univ.inf' Finset.univ_nonempty ψ ≤
      Metric.diam (Set.univ : Set (Fin d → S)) := by
  have hbdd : Bornology.IsBounded (Set.univ : Set (Fin d → S)) :=
    Set.Finite.isBounded Set.finite_univ
  rw [sub_le_iff_le_add]; refine Finset.sup'_le _ _ fun x _ ↦ ?_
  rw [← sub_le_iff_le_add']; refine Finset.le_inf' _ _ fun y _ ↦ ?_
  have hlip : |ψ x - ψ y| ≤ dist x y := by simpa [Real.dist_eq] using hψ.dist_le_mul x y
  linarith [le_abs_self (ψ x - ψ y), hlip,
    Metric.dist_le_diam_of_mem hbdd (Set.mem_univ x) (Set.mem_univ y)]

/-- Kantorovich–Rubinstein bridge `(wassersteinEDist 1 hp.toPMF.toMeasure
hq.toPMF.toMeasure).toReal = ipmDist lipschitzOneClass p q`. -/
theorem wassersteinEDist_toReal_eq_ipmDist {S : Type*} [Fintype S] {d : ℕ}
    [MetricSpace (Fin d → S)] [MeasurableSpace (Fin d → S)] [BorelSpace (Fin d → S)]
    {p q : (Fin d → S) → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) :
    (TauCeti.wassersteinEDist 1 hp.toPMF.toMeasure hq.toPMF.toMeasure).toReal =
      ipmDist lipschitzOneClass p q := by
  have hne : Nonempty (Fin d → S) := hp.nonempty
  let x₀ : Fin d → S := hne.some; let D : ℝ := Metric.diam (Set.univ : Set (Fin d → S))
  let μ := hp.toPMF.toMeasure; let ν := hq.toPMF.toMeasure
  have hkr : TauCeti.wassersteinEDist 1 μ ν = ⨆ (f : (Fin d → S) → ℝ) (_ : LipschitzWith 1 f),
      ENNReal.ofReal (∑ x, p x * f x - ∑ x, q x * f x) := by
    rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
    simp_rw [μ, ν, PMF.integral_eq_sum, smul_eq_mul, hp.toReal_toPMF_apply, hq.toReal_toPMF_apply]
  have hzero_lip : (0 : (Fin d → S) → ℝ) ∈ lipschitzOneClass :=
    (LipschitzWith.const (0 : ℝ)).weaken zero_le_one
  let S_img := (fun ψ : (Fin d → S) → ℝ ↦ |∑ x, p x * ψ x - ∑ x, q x * ψ x|) '' lipschitzOneClass
  have hbdd_set : BddAbove S_img := by
    refine ⟨2 * D, ?_⟩; rintro _ ⟨ψ, hψ, rfl⟩
    let φ : (Fin d → S) → ℝ := fun x ↦ ψ x - ψ x₀
    have hshift : ∑ x, p x * ψ x - ∑ x, q x * ψ x = ∑ x, p x * φ x - ∑ x, q x * φ x := by
      simp only [φ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one,
        hq.sum_eq_one, one_mul]; ring
    have hφ_le (x : Fin d → S) : |φ x| ≤ D := by
      have hlip : |ψ x - ψ x₀| ≤ dist x x₀ := by simpa [Real.dist_eq] using hψ.dist_le_mul x x₀
      exact hlip.trans (Metric.dist_le_diam_of_mem (Set.Finite.isBounded Set.finite_univ)
        (Set.mem_univ x) (Set.mem_univ x₀))
    dsimp only; rw [hshift]
    calc |∑ x, p x * φ x - ∑ x, q x * φ x|
        ≤ (∑ x, |p x * φ x|) + ∑ x, |q x * φ x| :=
          (abs_sub _ _).trans
            (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ (∑ x, p x * D) + ∑ x, q x * D := add_le_add
          (Finset.sum_le_sum fun x _ ↦ by
            rw [abs_mul, abs_of_nonneg (hp.nonneg x)]
            exact mul_le_mul_of_nonneg_left (hφ_le x) (hp.nonneg x))
          (Finset.sum_le_sum fun x _ ↦ by
            rw [abs_mul, abs_of_nonneg (hq.nonneg x)]
            exact mul_le_mul_of_nonneg_left (hφ_le x) (hq.nonneg x))
      _ = 2 * D := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, hp.sum_eq_one, hq.sum_eq_one, one_mul, two_mul]
  have h0_mem : (0 : ℝ) ∈ S_img := ⟨0, hzero_lip, by simp⟩
  have hw_le : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal (sSup S_img) := by
    rw [hkr]; exact iSup₂_le fun f hf ↦
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (le_csSup hbdd_set ⟨f, hf, rfl⟩))
  have hw_ne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw_le
  rw [ipmDist_def]; refine le_antisymm
    (ENNReal.toReal_le_of_le_ofReal (le_csSup hbdd_set h0_mem) hw_le) (csSup_le ⟨0, h0_mem⟩ ?_)
  rintro _ ⟨f, hf, rfl⟩
  have hofReal_le : ENNReal.ofReal |∑ x, p x * f x - ∑ x, q x * f x| ≤
      TauCeti.wassersteinEDist 1 μ ν := by
    rw [hkr]; rcases le_total 0 (∑ x, p x * f x - ∑ x, q x * f x) with hpos | hneg
    · rw [abs_of_nonneg hpos]; exact le_iSup₂ (f := fun (g : (Fin d → S) → ℝ)
        (_ : LipschitzWith 1 g) ↦ ENNReal.ofReal (∑ x, p x * g x - ∑ x, q x * g x)) f hf
    · have hneg_eq : |∑ x, p x * f x - ∑ x, q x * f x| =
          ∑ x, p x * (-f) x - ∑ x, q x * (-f) x := by
        rw [abs_of_nonpos hneg]; simp [Finset.sum_neg_distrib]; ring
      rw [hneg_eq]; exact le_iSup₂ (f := fun (g : (Fin d → S) → ℝ) (_ : LipschitzWith 1 g) ↦
        ENNReal.ofReal (∑ x, p x * g x - ∑ x, q x * g x)) (-f) hf.neg
  dsimp only
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono hw_ne_top hofReal_le

/-- Unit-ball function class in an RKHS `H` on `Fin d → S`. -/
def rkhsUnitBall {S : Type*} {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H (Fin d → S) ℝ] : Set ((Fin d → S) → ℝ) :=
  (fun f : H ↦ (f : (Fin d → S) → ℝ)) '' {f : H | ‖f‖ ≤ 1}

theorem rkhsUnitBall_def {S : Type*} {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H (Fin d → S) ℝ] :
    rkhsUnitBall H = (fun f : H ↦ (f : (Fin d → S) → ℝ)) '' {f : H | ‖f‖ ≤ 1} := by rfl

@[simp, grind =] theorem mem_rkhsUnitBall_iff {S : Type*} {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H (Fin d → S) ℝ]
    {ψ : (Fin d → S) → ℝ} : ψ ∈ rkhsUnitBall H ↔ ∃ f : H, ‖f‖ ≤ 1 ∧ (f : (Fin d → S) → ℝ) = ψ := by
  rfl

/-- Scalar diagonal evaluation `RKHS.kernel H x x 1` of a real-valued RKHS kernel is nonnegative. -/
theorem rkhs_kernel_diag_one_nonneg {S : Type*} {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Fin d → S) ℝ] (x : Fin d → S) :
    0 ≤ RKHS.kernel H x x 1 := by
  have h := RKHS.kernel_inner H x x (1 : ℝ) (1 : ℝ)
  simp only [RCLike.inner_apply, conj_trivial, one_mul] at h; exact h ▸ real_inner_self_nonneg

/-- Scalar diagonal `RKHS.kernel H x x 1` equals the operator norm `‖RKHS.kernel H x x‖`. -/
theorem rkhs_kernel_diag_one_eq_norm {S : Type*} {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Fin d → S) ℝ] (x : Fin d → S) :
    RKHS.kernel H x x 1 = ‖RKHS.kernel H x x‖ := by
  let L : ℝ →L[ℝ] ℝ := RKHS.kernel H x x; have hnn : 0 ≤ L 1 := rkhs_kernel_diag_one_nonneg x
  refine le_antisymm (by simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using L.le_opNorm (1 : ℝ)) ?_
  refine L.opNorm_le_bound hnn fun r ↦ ?_
  have hr : L r = r * L 1 := by simpa [smul_eq_mul] using L.map_smul r (1 : ℝ)
  rw [hr, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, mul_comm]

private lemma norm_le_iSup_sqrt_kernel_of_mem_rkhsUnitBall {S : Type*} [Fintype S] {d : ℕ}
    [Nonempty (Fin d → S)] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Fin d → S) ℝ] {ψ : (Fin d → S) → ℝ} (hψ : ψ ∈ rkhsUnitBall H) :
    ‖ψ‖ ≤ ⨆ x : Fin d → S, Real.sqrt (RKHS.kernel H x x 1) := by
  obtain ⟨f, hf, rfl⟩ := hψ
  have hbdd : BddAbove (Set.range fun x : Fin d → S ↦ Real.sqrt (RKHS.kernel H x x 1)) :=
    Set.Finite.bddAbove (Set.finite_range _)
  refine norm_le_of_forall_abs_le
    ((Real.sqrt_nonneg _).trans (le_ciSup hbdd (Classical.arbitrary (Fin d → S)))) fun x ↦ ?_
  have h1 := RKHS.norm_apply_le f x; rw [Real.norm_eq_abs, ← rkhs_kernel_diag_one_eq_norm x] at h1
  exact (h1.trans ((mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _)).trans_eq
    (one_mul _))).trans (le_ciSup hbdd x)

/-- Maximum mean discrepancy bridge `RKHS.mmd H hp.toPMF.toMeasure hq.toPMF.toMeasure =
ipmDist (rkhsUnitBall H) p q`. -/
theorem rkhs_mmd_eq_ipmDist {S : Type*} [Fintype S] {d : ℕ}
    [MeasurableSpace (Fin d → S)] [MeasurableSingletonClass (Fin d → S)] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Fin d → S) ℝ]
    {p q : (Fin d → S) → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) :
    RKHS.mmd H hp.toPMF.toMeasure hq.toPMF.toMeasure = ipmDist (rkhsUnitBall H) p q := by
  have hP : Integrable (RKHS.featureMap H) hp.toPMF.toMeasure := Integrable.of_finite
  have hQ : Integrable (RKHS.featureMap H) hq.toPMF.toMeasure := Integrable.of_finite
  rw [RKHS.mmd_eq_sSup_unitBall hP hQ, ipmDist_def]
  congr 1; ext r; constructor
  · rintro ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hf
    refine ⟨(f : (Fin d → S) → ℝ), ⟨f, hf, rfl⟩, ?_⟩
    simp only [PMF.integral_eq_sum, smul_eq_mul, hp.toReal_toPMF_apply, hq.toReal_toPMF_apply]
  · rintro ⟨ψ, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨f, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hf), ?_⟩
    simp only [PMF.integral_eq_sum, smul_eq_mul, hp.toReal_toPMF_apply, hq.toReal_toPMF_apply]

end IPMCarriersAndDualities

/-! ### 2. Unified and specialized IPM bounds for masked discrete diffusion -/

section MaskedIPMBounds

variable {S : Type*} [Fintype S] [DecidableEq S] (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
  (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint_β : IntervalIntegrable β volume 0 T)
  {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
  {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
  (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
  (hsTil_nn : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
  (hint_rev : IsIntegrableRateMatrix (approxRevGen (maskedRateMatrix m d β) sTil) T)
  (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
    0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
    sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
      (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2))
include hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd

/-- Unified sup-norm IPM bound for masked discrete diffusion. -/
theorem ipmDist_masked_le {Psi : Set ((Fin d → S) → ℝ)} (hPsi : Psi.Nonempty) {C_Psi : ℝ}
    (hC : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) :
    ipmDist Psi p₀ (approxReverseMarginal (maskedRateMatrix m d β) sTil T (maskedBaseDist m d) 0) ≤
      2 * C_Psi * ((d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) + Real.sqrt (2 * d) *
        Real.sqrt (∫ t in (0 : ℝ)..T, β t *
          (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d))) *
        Real.sqrt (seLoss (maskedRateMatrix m d β)
          (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T +
          (2 / 3 : ℝ) * cubicRemainderLoss m d β (forwardMarginal (maskedTokGenerator S m) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t))
            sTil T)) := by
  exact ipmDist_le hPsi _ _ fun ψ hψ ↦ (abs_expectation_sub_masked_le m d hT hnn hint_β hp₀
    hsTil_meas hsTil_nn hint_rev hsTil_bdd ψ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC ψ hψ) zero_le_two) (by positivity))

local notation "pTilMasked" =>
  approxReverseMarginal (maskedRateMatrix m d β) sTil T (maskedBaseDist m d) 0
local notation "maskedBound" =>
  (d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) + Real.sqrt (2 * d) *
    Real.sqrt (∫ t in (0 : ℝ)..T, β t *
      (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d))) *
    Real.sqrt (seLoss (maskedRateMatrix m d β)
      (forwardMarginal (maskedTokGenerator S m) d β T p₀)
      (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T +
      (2 / 3 : ℝ) * cubicRemainderLoss m d β (forwardMarginal (maskedTokGenerator S m) d β T p₀)
        (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T)

/-- Oscillation-centered unified IPM bound for masked discrete diffusion. -/
theorem ipmDist_masked_of_osc_le {Psi : Set ((Fin d → S) → ℝ)} (hPsi : Psi.Nonempty) {C_Psi : ℝ}
    (hosc : ∀ ψ ∈ Psi, ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C_Psi) :
    ipmDist Psi p₀ pTilMasked ≤ 2 * C_Psi * maskedBound := by
  refine ipmDist_le hPsi _ _ fun ψ hψ ↦ ?_; obtain ⟨a, b, hab, hψ_ab, hba⟩ := hosc ψ hψ
  exact (abs_expectation_sub_masked_centered_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev
    hsTil_bdd hab hψ_ab).trans (mul_le_mul_of_nonneg_right hba (by positivity))

/-- Half-unit sup-ball (`R = 1 / 2`, `C_Ψ = 1 / 2`) IPM bound for masked diffusion. -/
theorem ipmDist_supBall_half_masked_le :
    ipmDist (supBallClass (1 / 2)) p₀ pTilMasked ≤ maskedBound := by
  exact (ipmDist_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd
    (Psi := supBallClass (1 / 2)) ⟨0, fun _ ↦ by norm_num⟩ (C_Psi := 1 / 2)
    fun _ hψ ↦ norm_le_of_forall_abs_le (by norm_num) hψ).trans_eq (by ring)

/-- Unit sup-ball (`R = 1`, `C_Ψ = 1`) IPM bound for masked diffusion. -/
theorem ipmDist_supBall_one_masked_le :
    ipmDist (supBallClass 1) p₀ pTilMasked ≤ 2 * maskedBound := by
  exact (ipmDist_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd
    (Psi := supBallClass 1) ⟨0, fun _ ↦ by norm_num⟩ (C_Psi := 1)
    fun _ hψ ↦ norm_le_of_forall_abs_le zero_le_one hψ).trans_eq (by ring)

/-- Per-position test-class IPM bound for masked diffusion. -/
theorem ipmDist_perPosTestClass_masked_le (i : Fin d) {R : ℝ} (hR : 0 ≤ R) :
    ipmDist (perPosTestClass d S i R) p₀ pTilMasked ≤ 2 * R * maskedBound := by
  exact ipmDist_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd
    (Psi := perPosTestClass d S i R) ⟨0, 0, fun _ ↦ by simpa using hR, fun _ ↦ rfl⟩
    fun _ ⟨_, hf, hψ⟩ ↦ norm_le_of_forall_abs_le hR fun x ↦ by rw [hψ x]; exact hf (x i)

/-- Single-coordinate marginal TV bound (`C_Ψ = 1 / 2`) for masked diffusion. -/
theorem tvDistVec_coordMarginal_masked_le (i : Fin d) :
    ProbabilityTheory.tvDistVec (coordMarginal p₀ i) (coordMarginal pTilMasked i) ≤
      maskedBound := by
  have hipm := ipmDist_perPosTestClass_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn
    hint_rev hsTil_bdd i zero_le_one
  rw [← two_mul_tvDistVec_coordMarginal_eq_ipmDist] at hipm; linarith

/-- Union per-position test-class IPM bound for masked diffusion. -/
theorem ipmDist_perPosUnionTestClass_masked_le {R : ℝ} (hR : 0 ≤ R) :
    ipmDist (perPosUnionTestClass d S R) p₀ pTilMasked ≤ 2 * R * maskedBound := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show perPosUnionTestClass 0 S R = ∅ by ext ψ; simp, ipmDist_empty_eq_zero]
    positivity
  · obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp hd
    exact ipmDist_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd
      (Psi := perPosUnionTestClass d S R)
      ⟨0, i₀, 0, fun _ ↦ by simpa using hR, fun _ ↦ rfl⟩
      fun _ ⟨i, _, hf, hψ⟩ ↦ norm_le_of_forall_abs_le hR fun x ↦ by rw [hψ x]; exact hf (x i)

/-- Half-unit union per-position (`R = 1 / 2`, `C_Ψ = 1 / 2`) IPM bound for masked diffusion. -/
theorem ipmDist_perPosUnionTestClass_half_masked_le :
    ipmDist (perPosUnionTestClass d S (1 / 2)) p₀ pTilMasked ≤ maskedBound := by
  exact (ipmDist_perPosUnionTestClass_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn
    hint_rev hsTil_bdd (by norm_num)).trans_eq (by ring)

/-- Unit union per-position (`R = 1`, `C_Ψ = 1`) IPM bound for masked diffusion. -/
theorem ipmDist_perPosUnionTestClass_one_masked_le :
    ipmDist (perPosUnionTestClass d S 1) p₀ pTilMasked ≤ 2 * maskedBound := by
  exact (ipmDist_perPosUnionTestClass_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn
    hint_rev hsTil_bdd zero_le_one).trans_eq (by ring)

/-- Block marginal TV bound (`C_Ψ = 1 / 2`) for masked diffusion. -/
theorem tvDistVec_blockMarginal_masked_le (K : Finset (Fin d)) :
    ProbabilityTheory.tvDistVec (blockMarginal p₀ K) (blockMarginal pTilMasked K) ≤
      maskedBound := by
  have hipm := ipmDist_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd
    (Psi := blockTestClass K 1) ⟨0, 0, fun _ ↦ by norm_num, fun _ ↦ rfl⟩ (C_Psi := 1)
    fun _ ⟨_, hf, hψ⟩ ↦ norm_le_of_forall_abs_le zero_le_one fun x ↦ by rw [hψ x]; exact hf _
  rw [← two_mul_tvDistVec_blockMarginal_eq_ipmDist] at hipm; linarith

/-- Half-unit `k`-gram (`R = 1 / 2`, `C_Ψ = 1 / 2`) IPM bound for masked diffusion. -/
theorem ipmDist_kGramTestClass_half_masked_le (k : ℕ) :
    ipmDist (kGramTestClass d k S (1 / 2)) p₀ pTilMasked ≤ maskedBound := by
  refine (ipmDist_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd
    (Psi := kGramTestClass d k S (1 / 2))
    ⟨0, ∅, by simp, 0, fun _ ↦ by norm_num, fun _ ↦ rfl⟩ (C_Psi := 1 / 2) ?_).trans_eq (by ring)
  exact fun _ ⟨_, _, _, hf, hψ⟩ ↦
    norm_le_of_forall_abs_le (by norm_num) fun x ↦ by rw [hψ x]; exact hf _

/-- Unit `k`-gram (`R = 1`, `C_Ψ = 1`) IPM bound for masked diffusion. -/
theorem ipmDist_kGramTestClass_one_masked_le (k : ℕ) :
    ipmDist (kGramTestClass d k S 1) p₀ pTilMasked ≤ 2 * maskedBound := by
  refine (ipmDist_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd
    (Psi := kGramTestClass d k S 1)
    ⟨0, ∅, by simp, 0, fun _ ↦ by norm_num, fun _ ↦ rfl⟩ (C_Psi := 1) ?_).trans_eq (by ring)
  exact fun _ ⟨_, _, _, hf, hψ⟩ ↦
    norm_le_of_forall_abs_le zero_le_one fun x ↦ by rw [hψ x]; exact hf _

/-- Bounded-Lipschitz (`C_Ψ = 1`) IPM bound for masked diffusion. -/
theorem ipmDist_boundedLipschitz_masked_le [PseudoMetricSpace (Fin d → S)] :
    ipmDist boundedLipschitzClass p₀ pTilMasked ≤ 2 * maskedBound := by
  exact (ipmDist_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd
    (Psi := boundedLipschitzClass)
    ⟨0, fun _ ↦ by norm_num, (LipschitzWith.const (0 : ℝ)).weaken zero_le_one⟩ (C_Psi := 1)
    fun _ hψ ↦ norm_le_of_forall_abs_le zero_le_one hψ.1).trans_eq (by ring)

/-- Hamming `1`-Wasserstein (`C_Ψ = d / 2`) bound for masked diffusion. -/
theorem ipmDist_hammingW1_masked_le :
    ipmDist (hammingLipschitzClass d S) p₀ pTilMasked ≤ (d : ℝ) * maskedBound := by
  have := hp₀.nonempty
  exact (ipmDist_masked_of_osc_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd
    (Psi := hammingLipschitzClass d S) ⟨0, fun _ _ ↦ by simp⟩ (C_Psi := (d : ℝ) / 2) fun _ hψ ↦
      exists_osc_of_sup_sub_inf_le (by linarith [sup_sub_inf_le_of_mem_hammingLipschitzClass hψ])
    ).trans_eq (by ring)

/-- Embedding `1`-Wasserstein (`C_Ψ = diam / 2`) IPM bound for masked diffusion. -/
theorem ipmDist_lipschitzOne_masked_le [PseudoMetricSpace (Fin d → S)] :
    ipmDist lipschitzOneClass p₀ pTilMasked ≤
      Metric.diam (Set.univ : Set (Fin d → S)) * maskedBound := by
  have := hp₀.nonempty
  exact (ipmDist_masked_of_osc_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd
    (Psi := lipschitzOneClass) ⟨0, (LipschitzWith.const (0 : ℝ)).weaken zero_le_one⟩
    (C_Psi := Metric.diam (Set.univ : Set (Fin d → S)) / 2) fun _ hψ ↦
      exists_osc_of_sup_sub_inf_le (by linarith [sup_sub_inf_le_of_mem_lipschitzOneClass hψ])
    ).trans_eq (by ring)

/-- Measure-theoretic `1`-Wasserstein (`TauCeti.wassersteinEDist`) bound for masked diffusion. -/
theorem wassersteinEDist_masked_le [MetricSpace (Fin d → S)] [MeasurableSpace (Fin d → S)]
    [BorelSpace (Fin d → S)] :
    (TauCeti.wassersteinEDist 1 hp₀.toPMF.toMeasure
      (isProbDist_approxReverseMarginal (isProbDist_maskedBaseDist m d)
        (integrableOn_approxRevGen_of_isIntegrableRateMatrix hint_rev) hT).toPMF.toMeasure).toReal ≤
      Metric.diam (Set.univ : Set (Fin d → S)) * maskedBound := by
  rw [wassersteinEDist_toReal_eq_ipmDist]
  exact ipmDist_lipschitzOne_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd

/-- General-kernel RKHS MMD (`C_Ψ = sup_x √(K(x, x))`) bound for masked diffusion. -/
theorem ipmDist_mmd_general_masked_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Fin d → S) ℝ] :
    ipmDist (rkhsUnitBall H) p₀ pTilMasked ≤
      2 * (⨆ x : Fin d → S, Real.sqrt (RKHS.kernel H x x 1)) * maskedBound := by
  have := hp₀.nonempty
  exact ipmDist_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd
    (Psi := rkhsUnitBall H) ⟨0, 0, by simp, RKHS.coe_zero⟩
    fun _ hψ ↦ norm_le_iSup_sqrt_kernel_of_mem_rkhsUnitBall hψ

/-- Unit-bounded-kernel (`K(x, x) ≤ 1`, `C_Ψ = 1`) RKHS MMD bound for masked diffusion. -/
theorem ipmDist_mmd_unit_masked_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Fin d → S) ℝ] (hK : ∀ x : Fin d → S, RKHS.kernel H x x 1 ≤ 1) :
    ipmDist (rkhsUnitBall H) p₀ pTilMasked ≤ 2 * maskedBound := by
  have := hp₀.nonempty
  have hsup : (⨆ x : Fin d → S, Real.sqrt (RKHS.kernel H x x 1)) ≤ 1 :=
    ciSup_le fun x ↦ Real.sqrt_le_one.mpr (hK x)
  exact (ipmDist_mmd_general_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev
    hsTil_bdd).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup zero_le_two)
      (by positivity)).trans_eq (by ring))

/-- Measure-theoretic general-kernel RKHS MMD (`RKHS.mmd`) bound for masked diffusion. -/
theorem rkhs_mmd_general_masked_le [MeasurableSpace (Fin d → S)]
    [MeasurableSingletonClass (Fin d → S)] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Fin d → S) ℝ] :
    RKHS.mmd H hp₀.toPMF.toMeasure
      (isProbDist_approxReverseMarginal (isProbDist_maskedBaseDist m d)
        (integrableOn_approxRevGen_of_isIntegrableRateMatrix hint_rev) hT).toPMF.toMeasure ≤
      2 * (⨆ x : Fin d → S, Real.sqrt (RKHS.kernel H x x 1)) * maskedBound := by
  rw [rkhs_mmd_eq_ipmDist]
  exact ipmDist_mmd_general_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd

/-- Measure-theoretic unit-bounded-kernel (`K(x, x) ≤ 1`) RKHS MMD (`RKHS.mmd`) bound for
masked diffusion. -/
theorem rkhs_mmd_unit_masked_le [MeasurableSpace (Fin d → S)]
    [MeasurableSingletonClass (Fin d → S)] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Fin d → S) ℝ]
    (hK : ∀ x : Fin d → S, RKHS.kernel H x x 1 ≤ 1) :
    RKHS.mmd H hp₀.toPMF.toMeasure
      (isProbDist_approxReverseMarginal (isProbDist_maskedBaseDist m d)
        (integrableOn_approxRevGen_of_isIntegrableRateMatrix hint_rev) hT).toPMF.toMeasure ≤
      2 * maskedBound := by
  rw [rkhs_mmd_eq_ipmDist]
  exact ipmDist_mmd_unit_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd hK

end MaskedIPMBounds

/-! ### 3. Unified and specialized IPM bounds for uniform discrete diffusion -/

section UniformIPMBounds

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
  (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint_β : IntervalIntegrable β volume 0 T)
  {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
  {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
  (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
  (hsTil_nn : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
  (hint_rev : IsIntegrableRateMatrix (approxRevGen (uniformRateMatrix S d β) sTil) T)
  (hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x,
    forwardMarginal (uniformTokGenerator S) d β T p₀ t x * ∑ y ∈ Finset.univ.erase x,
      uniformRateMatrix S d β t y x *
        (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y - sTil t x y) ^ 2)
    volume 0 T)
include hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int

/-- Unified sup-norm IPM bound for uniform discrete diffusion. -/
theorem ipmDist_uniform_le {Psi : Set ((Fin d → S) → ℝ)} (hPsi : Psi.Nonempty) {C_Psi : ℝ}
    (hC : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) :
    ipmDist Psi p₀ (approxReverseMarginal (uniformRateMatrix S d β) sTil T
        (uniformBaseDist S d) 0) ≤
      2 * C_Psi * ((d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) + Real.sqrt (2 * d) *
        Real.sqrt (∫ t in (0 : ℝ)..T, β t) * Real.sqrt (wsmLoss (uniformRateMatrix S d β)
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
          sTil T)) := by
  exact ipmDist_le hPsi _ _ fun ψ hψ ↦ (abs_expectation_sub_uniform_le d hT hnn hint_β hp₀
    hsTil_meas hsTil_nn hint_rev hwsm_int ψ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC ψ hψ) zero_le_two) (by positivity))

local notation "pTilUniform" =>
  approxReverseMarginal (uniformRateMatrix S d β) sTil T (uniformBaseDist S d) 0
local notation "uniformBound" =>
  (d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) + Real.sqrt (2 * d) *
    Real.sqrt (∫ t in (0 : ℝ)..T, β t) * Real.sqrt (wsmLoss (uniformRateMatrix S d β)
      (forwardMarginal (uniformTokGenerator S) d β T p₀)
      (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t)) sTil T)

/-- Oscillation-centered unified IPM bound for uniform discrete diffusion. -/
theorem ipmDist_uniform_of_osc_le {Psi : Set ((Fin d → S) → ℝ)} (hPsi : Psi.Nonempty) {C_Psi : ℝ}
    (hosc : ∀ ψ ∈ Psi, ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C_Psi) :
    ipmDist Psi p₀ pTilUniform ≤ 2 * C_Psi * uniformBound := by
  refine ipmDist_le hPsi _ _ fun ψ hψ ↦ ?_; obtain ⟨a, b, hab, hψ_ab, hba⟩ := hosc ψ hψ
  exact (abs_expectation_sub_uniform_centered_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev
    hwsm_int hab hψ_ab).trans (mul_le_mul_of_nonneg_right hba (by positivity))

/-- Half-unit sup-ball (`R = 1 / 2`, `C_Ψ = 1 / 2`) IPM bound for uniform diffusion. -/
theorem ipmDist_supBall_half_uniform_le :
    ipmDist (supBallClass (1 / 2)) p₀ pTilUniform ≤ uniformBound := by
  exact (ipmDist_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int
    (Psi := supBallClass (1 / 2)) ⟨0, fun _ ↦ by norm_num⟩ (C_Psi := 1 / 2)
    fun _ hψ ↦ norm_le_of_forall_abs_le (by norm_num) hψ).trans_eq (by ring)

/-- Unit sup-ball (`R = 1`, `C_Ψ = 1`) IPM bound for uniform diffusion. -/
theorem ipmDist_supBall_one_uniform_le :
    ipmDist (supBallClass 1) p₀ pTilUniform ≤ 2 * uniformBound := by
  exact (ipmDist_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int
    (Psi := supBallClass 1) ⟨0, fun _ ↦ by norm_num⟩ (C_Psi := 1)
    fun _ hψ ↦ norm_le_of_forall_abs_le zero_le_one hψ).trans_eq (by ring)

/-- Per-position test-class IPM bound for uniform diffusion. -/
theorem ipmDist_perPosTestClass_uniform_le (i : Fin d) {R : ℝ} (hR : 0 ≤ R) :
    ipmDist (perPosTestClass d S i R) p₀ pTilUniform ≤ 2 * R * uniformBound := by
  exact ipmDist_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int
    (Psi := perPosTestClass d S i R) ⟨0, 0, fun _ ↦ by simpa using hR, fun _ ↦ rfl⟩
    fun _ ⟨_, hf, hψ⟩ ↦ norm_le_of_forall_abs_le hR fun x ↦ by rw [hψ x]; exact hf (x i)

/-- Single-coordinate marginal TV bound (`C_Ψ = 1 / 2`) for uniform diffusion. -/
theorem tvDistVec_coordMarginal_uniform_le (i : Fin d) :
    ProbabilityTheory.tvDistVec (coordMarginal p₀ i) (coordMarginal pTilUniform i) ≤
      uniformBound := by
  have hipm := ipmDist_perPosTestClass_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn
    hint_rev hwsm_int i zero_le_one
  rw [← two_mul_tvDistVec_coordMarginal_eq_ipmDist] at hipm; linarith

/-- Union per-position test-class IPM bound for uniform diffusion. -/
theorem ipmDist_perPosUnionTestClass_uniform_le {R : ℝ} (hR : 0 ≤ R) :
    ipmDist (perPosUnionTestClass d S R) p₀ pTilUniform ≤ 2 * R * uniformBound := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show perPosUnionTestClass 0 S R = ∅ by ext ψ; simp, ipmDist_empty_eq_zero]
    positivity
  · obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp hd
    exact ipmDist_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int
      (Psi := perPosUnionTestClass d S R)
      ⟨0, i₀, 0, fun _ ↦ by simpa using hR, fun _ ↦ rfl⟩
      fun _ ⟨i, _, hf, hψ⟩ ↦ norm_le_of_forall_abs_le hR fun x ↦ by rw [hψ x]; exact hf (x i)

/-- Half-unit union per-position (`R = 1 / 2`, `C_Ψ = 1 / 2`) IPM bound for uniform diffusion. -/
theorem ipmDist_perPosUnionTestClass_half_uniform_le :
    ipmDist (perPosUnionTestClass d S (1 / 2)) p₀ pTilUniform ≤ uniformBound := by
  exact (ipmDist_perPosUnionTestClass_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn
    hint_rev hwsm_int (by norm_num)).trans_eq (by ring)

/-- Unit union per-position (`R = 1`, `C_Ψ = 1`) IPM bound for uniform diffusion. -/
theorem ipmDist_perPosUnionTestClass_one_uniform_le :
    ipmDist (perPosUnionTestClass d S 1) p₀ pTilUniform ≤ 2 * uniformBound := by
  exact (ipmDist_perPosUnionTestClass_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn
    hint_rev hwsm_int zero_le_one).trans_eq (by ring)

/-- Block marginal TV bound (`C_Ψ = 1 / 2`) for uniform diffusion. -/
theorem tvDistVec_blockMarginal_uniform_le (K : Finset (Fin d)) :
    ProbabilityTheory.tvDistVec (blockMarginal p₀ K) (blockMarginal pTilUniform K) ≤
      uniformBound := by
  have hipm := ipmDist_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int
    (Psi := blockTestClass K 1) ⟨0, 0, fun _ ↦ by norm_num, fun _ ↦ rfl⟩ (C_Psi := 1)
    fun _ ⟨_, hf, hψ⟩ ↦ norm_le_of_forall_abs_le zero_le_one fun x ↦ by rw [hψ x]; exact hf _
  rw [← two_mul_tvDistVec_blockMarginal_eq_ipmDist] at hipm; linarith

/-- Half-unit `k`-gram (`R = 1 / 2`, `C_Ψ = 1 / 2`) IPM bound for uniform diffusion. -/
theorem ipmDist_kGramTestClass_half_uniform_le (k : ℕ) :
    ipmDist (kGramTestClass d k S (1 / 2)) p₀ pTilUniform ≤ uniformBound := by
  refine (ipmDist_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int
    (Psi := kGramTestClass d k S (1 / 2))
    ⟨0, ∅, by simp, 0, fun _ ↦ by norm_num, fun _ ↦ rfl⟩ (C_Psi := 1 / 2) ?_).trans_eq (by ring)
  exact fun _ ⟨_, _, _, hf, hψ⟩ ↦
    norm_le_of_forall_abs_le (by norm_num) fun x ↦ by rw [hψ x]; exact hf _

/-- Unit `k`-gram (`R = 1`, `C_Ψ = 1`) IPM bound for uniform diffusion. -/
theorem ipmDist_kGramTestClass_one_uniform_le (k : ℕ) :
    ipmDist (kGramTestClass d k S 1) p₀ pTilUniform ≤ 2 * uniformBound := by
  refine (ipmDist_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int
    (Psi := kGramTestClass d k S 1)
    ⟨0, ∅, by simp, 0, fun _ ↦ by norm_num, fun _ ↦ rfl⟩ (C_Psi := 1) ?_).trans_eq (by ring)
  exact fun _ ⟨_, _, _, hf, hψ⟩ ↦
    norm_le_of_forall_abs_le zero_le_one fun x ↦ by rw [hψ x]; exact hf _

/-- Bounded-Lipschitz (`C_Ψ = 1`) IPM bound for uniform diffusion. -/
theorem ipmDist_boundedLipschitz_uniform_le [PseudoMetricSpace (Fin d → S)] :
    ipmDist boundedLipschitzClass p₀ pTilUniform ≤ 2 * uniformBound := by
  exact (ipmDist_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int
    (Psi := boundedLipschitzClass)
    ⟨0, fun _ ↦ by norm_num, (LipschitzWith.const (0 : ℝ)).weaken zero_le_one⟩ (C_Psi := 1)
    fun _ hψ ↦ norm_le_of_forall_abs_le zero_le_one hψ.1).trans_eq (by ring)

/-- Hamming `1`-Wasserstein (`C_Ψ = d / 2`) bound for uniform diffusion. -/
theorem ipmDist_hammingW1_uniform_le :
    ipmDist (hammingLipschitzClass d S) p₀ pTilUniform ≤ (d : ℝ) * uniformBound := by
  have := hp₀.nonempty
  exact (ipmDist_uniform_of_osc_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int
    (Psi := hammingLipschitzClass d S) ⟨0, fun _ _ ↦ by simp⟩ (C_Psi := (d : ℝ) / 2) fun _ hψ ↦
      exists_osc_of_sup_sub_inf_le (by linarith [sup_sub_inf_le_of_mem_hammingLipschitzClass hψ])
    ).trans_eq (by ring)

/-- Embedding `1`-Wasserstein (`C_Ψ = diam / 2`) IPM bound for uniform diffusion. -/
theorem ipmDist_lipschitzOne_uniform_le [PseudoMetricSpace (Fin d → S)] :
    ipmDist lipschitzOneClass p₀ pTilUniform ≤
      Metric.diam (Set.univ : Set (Fin d → S)) * uniformBound := by
  have := hp₀.nonempty
  exact (ipmDist_uniform_of_osc_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int
    (Psi := lipschitzOneClass) ⟨0, (LipschitzWith.const (0 : ℝ)).weaken zero_le_one⟩
    (C_Psi := Metric.diam (Set.univ : Set (Fin d → S)) / 2) fun _ hψ ↦
      exists_osc_of_sup_sub_inf_le (by linarith [sup_sub_inf_le_of_mem_lipschitzOneClass hψ])
    ).trans_eq (by ring)

/-- Measure-theoretic `1`-Wasserstein (`TauCeti.wassersteinEDist`) bound for uniform diffusion. -/
theorem wassersteinEDist_uniform_le [MetricSpace (Fin d → S)] [MeasurableSpace (Fin d → S)]
    [BorelSpace (Fin d → S)] :
    (TauCeti.wassersteinEDist 1 hp₀.toPMF.toMeasure
      (isProbDist_approxReverseMarginal (isProbDist_uniformBaseDist S d)
        (integrableOn_approxRevGen_of_isIntegrableRateMatrix hint_rev) hT).toPMF.toMeasure).toReal ≤
      Metric.diam (Set.univ : Set (Fin d → S)) * uniformBound := by
  rw [wassersteinEDist_toReal_eq_ipmDist]
  exact ipmDist_lipschitzOne_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int

/-- General-kernel RKHS MMD (`C_Ψ = sup_x √(K(x, x))`) bound for uniform diffusion. -/
theorem ipmDist_mmd_general_uniform_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Fin d → S) ℝ] :
    ipmDist (rkhsUnitBall H) p₀ pTilUniform ≤
      2 * (⨆ x : Fin d → S, Real.sqrt (RKHS.kernel H x x 1)) * uniformBound := by
  have := hp₀.nonempty
  exact ipmDist_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int
    (Psi := rkhsUnitBall H) ⟨0, 0, by simp, RKHS.coe_zero⟩
    fun _ hψ ↦ norm_le_iSup_sqrt_kernel_of_mem_rkhsUnitBall hψ

/-- Unit-bounded-kernel (`K(x, x) ≤ 1`, `C_Ψ = 1`) RKHS MMD bound for uniform diffusion. -/
theorem ipmDist_mmd_unit_uniform_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Fin d → S) ℝ] (hK : ∀ x : Fin d → S, RKHS.kernel H x x 1 ≤ 1) :
    ipmDist (rkhsUnitBall H) p₀ pTilUniform ≤ 2 * uniformBound := by
  have := hp₀.nonempty
  have hsup : (⨆ x : Fin d → S, Real.sqrt (RKHS.kernel H x x 1)) ≤ 1 :=
    ciSup_le fun x ↦ Real.sqrt_le_one.mpr (hK x)
  exact (ipmDist_mmd_general_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev
    hwsm_int).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup zero_le_two)
      (by positivity)).trans_eq (by ring))

/-- Measure-theoretic general-kernel RKHS MMD (`RKHS.mmd`) bound for uniform diffusion. -/
theorem rkhs_mmd_general_uniform_le [MeasurableSpace (Fin d → S)]
    [MeasurableSingletonClass (Fin d → S)] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Fin d → S) ℝ] :
    RKHS.mmd H hp₀.toPMF.toMeasure
      (isProbDist_approxReverseMarginal (isProbDist_uniformBaseDist S d)
        (integrableOn_approxRevGen_of_isIntegrableRateMatrix hint_rev) hT).toPMF.toMeasure ≤
      2 * (⨆ x : Fin d → S, Real.sqrt (RKHS.kernel H x x 1)) * uniformBound := by
  rw [rkhs_mmd_eq_ipmDist]
  exact ipmDist_mmd_general_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int

/-- Measure-theoretic unit-bounded-kernel (`K(x, x) ≤ 1`) RKHS MMD (`RKHS.mmd`) bound for
uniform diffusion. -/
theorem rkhs_mmd_unit_uniform_le [MeasurableSpace (Fin d → S)]
    [MeasurableSingletonClass (Fin d → S)] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Fin d → S) ℝ]
    (hK : ∀ x : Fin d → S, RKHS.kernel H x x 1 ≤ 1) :
    RKHS.mmd H hp₀.toPMF.toMeasure
      (isProbDist_approxReverseMarginal (isProbDist_uniformBaseDist S d)
        (integrableOn_approxRevGen_of_isIntegrableRateMatrix hint_rev) hT).toPMF.toMeasure ≤
      2 * uniformBound := by
  rw [rkhs_mmd_eq_ipmDist]
  exact ipmDist_mmd_unit_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int hK

end UniformIPMBounds

end Papers.arxiv_2605_17232

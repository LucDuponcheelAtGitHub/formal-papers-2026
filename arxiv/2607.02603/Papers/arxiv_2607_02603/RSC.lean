module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Biondi, Mirco Tribastone, Max
   Tschaikowski, "Scaling Weisfeiler-Leman Expressiveness Analysis to Massive Graphs with GPUs",
   arXiv:2607.02603, https://arxiv.org/abs/2607.02603. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SetPartition.Basic
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2607_02603.Background

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_02603.ModularRoots

/-!
# Randomized Stable Coloring (Algorithm 1 and Theorem 1)

This module formalizes Section 4.1 (Randomized Stable Coloring, Algorithm 1 `alg:rsc`, and
Theorem 1 `thm:rsc`) of Biondi, Tribastone, and Tschaikowski,
*Scaling Weisfeiler-Leman Expressiveness Analysis to Massive Graphs with GPUs*
(`arXiv:2607.02603`, `main.tex:212-303, 864-887`).

## Main definitions

- `Papers.arxiv_2607_02603.refineStep`: one refinement step `H ⊓ ker (A *ᵥ (v ∘ mk H))` over
  `ZMod (2 ^ q)`.
- `Papers.arxiv_2607_02603.uniformBlockEmb`: uniform distribution on injective block assignments
  `Quotient H ↪ ZMod (2 ^ q)` (exact distribution of rejection sampling in Lines 3-5 of
  Algorithm 1).
- `Papers.arxiv_2607_02603.rscPMF`: exact output distribution `PMF (Setoid V)` of Algorithm 1
  (`alg:rsc`), defined by well-founded recursion on `|V| - blocks H`.
- `Papers.arxiv_2607_02603.rscExpectedIters`, `rscExpectedDraws`, `rscExpectedTime`, `rscSpace`:
  exact expected iteration count, expected rejection-sampling draws, expected operation count, and
  space usage of Algorithm 1.

## Main results

- `Papers.arxiv_2607_02603.filter_uniform_injective_eq`: rejection sampling from uniform
  block-constant vectors yields `uniformBlockEmb`.
- `Papers.arxiv_2607_02603.mem_support_rscPMF_bounds`: Algorithm 1 never over-refines
  (`H* ≤ H_out ≤ H₀` with probability 1).
- `Papers.arxiv_2607_02603.rsc_single_step_stall_prob_le`: per-iteration error bound
  `≤ (5 / 3) * 2^(-q/2) ≤ 10⁻⁹` (`main.tex:517, 865-878`).
- `Papers.arxiv_2607_02603.thm_rsc_error_prob_le_sharp` and
  `Papers.arxiv_2607_02603.thm_rsc_error_prob_le_ten_neg_nine_of_precision`: sharp repaired
  overall error probability bounds for Theorem 1 (`thm:rsc`).
- `Papers.arxiv_2607_02603.thm_rsc_expected_time_le`,
  `Papers.arxiv_2607_02603.thm_rsc_expected_time_le_nm`, and
  `Papers.arxiv_2607_02603.thm_rsc_space_le`: expected worst-case `O(nm)` time complexity and
  `O(m)` space complexity of Algorithm 1 (`thm:rsc`, `main.tex:295-296, 885-886`).
-/

public section

namespace Papers.arxiv_2607_02603

open Cslib.SetPartition Cslib.Probability.PMF
open scoped Matrix

section RefinementStep

variable {V : Type*} [Fintype V]

/-- Single iteration of Algorithm 1 (`alg:rsc`, lines 6-7): given an injective block assignment
`v : Quotient H ↪ ZMod (2 ^ q)`, compute `z = A w mod 2^q` for `w_i = v (⟦i⟧)` and return the
coarsest partition refining `H` on which `z` is constant, namely `H ⊓ Setoid.ker z`. -/
noncomputable def refineStep (A : Matrix V V ℕ) (q : ℕ) (H : Setoid V)
    (v : Quotient H ↪ ZMod (2 ^ q)) : Setoid V :=
  H ⊓ Setoid.ker ((A.map (Nat.cast : ℕ → ZMod (2 ^ q))) *ᵥ fun i ↦ v (Quotient.mk H i))

/-- Relational characterization of `refineStep`: two vertices remain equivalent iff they were
equivalent in `H` and receive the same modular matrix-vector product entry. -/
theorem refineStep_iff (A : Matrix V V ℕ) (q : ℕ) (H : Setoid V)
    (v : Quotient H ↪ ZMod (2 ^ q)) (i j : V) :
    refineStep A q H v i j ↔
      H i j ∧
        ((A.map (Nat.cast : ℕ → ZMod (2 ^ q))) *ᵥ fun l ↦ v (Quotient.mk H l)) i =
        ((A.map (Nat.cast : ℕ → ZMod (2 ^ q))) *ᵥ fun l ↦ v (Quotient.mk H l)) j :=
  Iff.rfl

/-- `refineStep` always refines `H`. -/
theorem refineStep_le (A : Matrix V V ℕ) (q : ℕ) (H : Setoid V)
    (v : Quotient H ↪ ZMod (2 ^ q)) :
    refineStep A q H v ≤ H :=
  inf_le_left

/-- Any stable coloring `K` refining `H` also refines `refineStep A q H v`: Algorithm 1 never
over-refines. -/
theorem le_refineStep_of_isStableColoring (A : Matrix V V ℕ) (q : ℕ) {H K : Setoid V}
    (hle : K ≤ H) (hK : IsStableColoring A K) (v : Quotient H ↪ ZMod (2 ^ q)) :
    K ≤ refineStep A q H v := by
  refine le_inf hle fun i j hij ↦ ?_
  have hw : (fun l ↦ v (Quotient.mk H l)) ∈ blockConstSubspace (ZMod (2 ^ q)) K :=
    (mem_blockConstSubspace_iff (ZMod (2 ^ q)) K _).mpr fun x y hxy ↦ by
      simp only [Quotient.sound (hle hxy)]
  have hmem := mulVec_mem_blockConstSubspace_of_isStableColoring (ZMod (2 ^ q)) A K hK hw
  exact (mem_blockConstSubspace_iff (ZMod (2 ^ q)) K _).mp hmem hij

/-- If `H` is already a stable coloring, `refineStep` leaves `H` unchanged for every probe `v`. -/
theorem refineStep_eq_self_of_isStableColoring (A : Matrix V V ℕ) (q : ℕ) {H : Setoid V}
    (hH : IsStableColoring A H) (v : Quotient H ↪ ZMod (2 ^ q)) :
    refineStep A q H v = H :=
  le_antisymm (refineStep_le A q H v) (le_refineStep_of_isStableColoring A q le_rfl hH v)

/-- The coarsest stable coloring refining `H₀` refines every `refineStep` from any intermediate
partition `H`. -/
theorem coarsestStableColoringRefining_le_refineStep (A : Matrix V V ℕ) (q : ℕ) {H₀ H : Setoid V}
    (hlo : coarsestStableColoringRefining A H₀ ≤ H) (v : Quotient H ↪ ZMod (2 ^ q)) :
    coarsestStableColoringRefining A H₀ ≤ refineStep A q H v :=
  le_refineStep_of_isStableColoring A q hlo (isStableColoring_coarsestStableColoringRefining A H₀) v

/-- Whenever `|V| ≤ 2^q`, injective block colorings `Quotient H ↪ ZMod (2 ^ q)` exist. -/
theorem nonempty_embedding_zmod (H : Setoid V) (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q) :
    Nonempty (Quotient H ↪ ZMod (2 ^ q)) := by
  classical
  have : NeZero (2 ^ q) := ⟨by positivity⟩
  have hle : Fintype.card (Quotient H) ≤ Fintype.card (ZMod (2 ^ q)) := by
    rw [ZMod.card, ← Nat.card_eq_fintype_card]
    exact (blocks_le_card H).trans (by simpa only [Nat.card_eq_fintype_card] using hcard)
  exact Function.Embedding.nonempty_of_card_le hle

/-- Uniform distribution on injective block assignments `Quotient H ↪ ZMod (2 ^ q)` (the exact
output distribution of the rejection-sampling loop in lines 3-5 of Algorithm 1). -/
noncomputable def uniformBlockEmb (H : Setoid V) (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q) :
    PMF (Quotient H ↪ ZMod (2 ^ q)) := by
  classical
  have : NeZero (2 ^ q) := ⟨by positivity⟩
  have : Nonempty (Quotient H ↪ ZMod (2 ^ q)) := nonempty_embedding_zmod H q hcard
  exact uniformOfFintype (Quotient H ↪ ZMod (2 ^ q))

/-- `uniformBlockEmb` equals `uniformOfFintype` for any `Fintype` and `Nonempty` instances on
`Quotient H ↪ ZMod (2 ^ q)`. -/
theorem uniformBlockEmb_eq_uniformOfFintype (H : Setoid V) (q : ℕ)
    (hcard : Fintype.card V ≤ 2 ^ q)
    [Fintype (Quotient H ↪ ZMod (2 ^ q))] [Nonempty (Quotient H ↪ ZMod (2 ^ q))] :
    uniformBlockEmb H q hcard = uniformOfFintype (Quotient H ↪ ZMod (2 ^ q)) := by
  unfold uniformBlockEmb
  congr!

/-- Conditioning a uniformly random vector `Quotient H → ZMod (2 ^ q)` on injectivity yields
precisely `uniformBlockEmb` pushed forward along coercion to functions. -/
theorem filter_uniform_injective_eq (H : Setoid V) (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q)
    [Fintype (Quotient H → ZMod (2 ^ q))] :
    let embToFun : (Quotient H ↪ ZMod (2 ^ q)) → (Quotient H → ZMod (2 ^ q)) := fun e ↦ e
    have : Nonempty (Quotient H → ZMod (2 ^ q)) := ⟨fun _ ↦ 0⟩
    ∃ hsupp : ∃ f ∈ { g : Quotient H → ZMod (2 ^ q) | Function.Injective g },
        f ∈ (uniformOfFintype (Quotient H → ZMod (2 ^ q))).support,
      (uniformOfFintype (Quotient H → ZMod (2 ^ q))).filter
          { g : Quotient H → ZMod (2 ^ q) | Function.Injective g } hsupp =
        (uniformBlockEmb H q hcard).map embToFun := by
  classical
  intro embToFun
  have : NeZero (2 ^ q) := ⟨by positivity⟩
  have : Nonempty (Quotient H → ZMod (2 ^ q)) := ⟨fun _ ↦ 0⟩
  have : Nonempty (Quotient H ↪ ZMod (2 ^ q)) := nonempty_embedding_zmod H q hcard
  obtain ⟨e₀⟩ := ‹Nonempty (Quotient H ↪ ZMod (2 ^ q))›
  have hsupp : ∃ f ∈ { g : Quotient H → ZMod (2 ^ q) | Function.Injective g },
      f ∈ (uniformOfFintype (Quotient H → ZMod (2 ^ q))).support :=
    ⟨e₀, e₀.injective, mem_support_uniformOfFintype _⟩
  refine ⟨hsupp, ?_⟩
  ext f
  rw [PMF.filter_apply]
  have hcard_eq :
      (Finset.univ.filter
          fun g : Quotient H → ZMod (2 ^ q) ↦ g ∈ { g | Function.Injective g }).card =
        Fintype.card (Quotient H ↪ ZMod (2 ^ q)) := by
    let e : { g : Quotient H → ZMod (2 ^ q) // Function.Injective g } ≃
        (Quotient H ↪ ZMod (2 ^ q)) :=
      { toFun := fun g ↦ ⟨g.1, g.2⟩
        invFun := fun g ↦ ⟨g, g.injective⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_congr e, Fintype.card_subtype]
    congr 1
  have hmeas :
      (uniformOfFintype (Quotient H → ZMod (2 ^ q))).toOuterMeasure
          { g : Quotient H → ZMod (2 ^ q) | Function.Injective g } =
        (Fintype.card (Quotient H ↪ ZMod (2 ^ q)) : ENNReal) *
          (Fintype.card (Quotient H → ZMod (2 ^ q)) : ENNReal)⁻¹ := by
    rw [toOuterMeasure_uniformOfFintype, hcard_eq]
  have hemb_inj : Function.Injective embToFun := fun _ _ h ↦ DFunLike.coe_injective h
  by_cases hf : Function.Injective f
  · let e_f : Quotient H ↪ ZMod (2 ^ q) := ⟨f, hf⟩
    have hmap : ((uniformBlockEmb H q hcard).map embToFun) f =
        uniformBlockEmb H q hcard e_f :=
      map_apply_of_injective _ hemb_inj e_f
    rw [Set.indicator_of_mem hf, hmap, ← PMF.toOuterMeasure_apply, hmeas,
      uniformBlockEmb_eq_uniformOfFintype]
    simp only [uniformOfFintype_apply]
    have hfun_ne : (Fintype.card (Quotient H → ZMod (2 ^ q)) : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hfun_top : (Fintype.card (Quotient H → ZMod (2 ^ q)) : ENNReal) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    have hemb_ne : (Fintype.card (Quotient H ↪ ZMod (2 ^ q)) : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hemb_top : (Fintype.card (Quotient H ↪ ZMod (2 ^ q)) : ENNReal) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    rw [ENNReal.mul_inv (Or.inl hemb_ne) (Or.inl hemb_top), inv_inv, mul_left_comm,
      ENNReal.inv_mul_cancel hfun_ne hfun_top, mul_one]
  · rw [Set.indicator_of_notMem hf, zero_mul]
    symm
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro g
    have hne : f ≠ embToFun g := fun h ↦ hf (h ▸ g.injective)
    simp [hne]

end RefinementStep

section RSCAlgorithm

variable {V : Type*} [Fintype V]

/-- Exact output distribution of Algorithm 1 (Randomized Stable Coloring, `alg:rsc`,
`main.tex:267-287`) starting from initial partition `H`, defined by well-founded recursion on
`|V| - blocks H`. -/
noncomputable def rscPMF (A : Matrix V V ℕ) (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q)
    (H : Setoid V) : PMF (Setoid V) :=
  (uniformBlockEmb H q hcard).bind fun v ↦
    @dite _ (refineStep A q H v = H) (Classical.propDecidable _)
      (fun _ ↦ PMF.pure H)
      (fun _h ↦ rscPMF A q hcard (refineStep A q H v))
termination_by Fintype.card V - blocks H
decreasing_by
  have hlt : refineStep A q H v < H := lt_of_le_of_ne (refineStep_le A q H v) _h
  have hblt : blocks H < blocks (refineStep A q H v) := blocks_lt_of_lt hlt
  have hble : blocks (refineStep A q H v) ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using blocks_le_card (refineStep A q H v)
  omega

/-- Unfolding equation for `rscPMF`. -/
theorem rscPMF_eq (A : Matrix V V ℕ) (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q) (H : Setoid V)
    [DecidablePred fun v : Quotient H ↪ ZMod (2 ^ q) ↦ refineStep A q H v = H] :
    rscPMF A q hcard H =
      (uniformBlockEmb H q hcard).bind fun v ↦
        if refineStep A q H v = H then PMF.pure H
        else rscPMF A q hcard (refineStep A q H v) := by
  rw [rscPMF]
  congr 1
  funext v
  by_cases h : refineStep A q H v = H <;> simp [h]

/-- Starting from a stable coloring `H`, Algorithm 1 terminates in one step and returns `H` with
probability 1. -/
theorem rscPMF_of_isStableColoring (A : Matrix V V ℕ) (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q)
    {H : Setoid V} (hH : IsStableColoring A H) :
    rscPMF A q hcard H = PMF.pure H := by
  classical
  rw [rscPMF_eq]
  have hcongr : ∀ v ∈ (uniformBlockEmb H q hcard).support,
      (if refineStep A q H v = H then PMF.pure H else rscPMF A q hcard (refineStep A q H v)) =
        PMF.pure H := by
    intro v _
    simp only [refineStep_eq_self_of_isStableColoring A q hH v, ↓reduceIte]
  rw [bind_congr_on_support _ _ _ hcongr, PMF.bind_const]

/-- Support invariant: every output `K` in the support of `rscPMF A q hcard H₀` lies between the
coarsest stable coloring refining `H₀` and `H₀` itself. -/
theorem mem_support_rscPMF_bounds (A : Matrix V V ℕ) (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q)
    (H₀ : Setoid V) :
    ∀ K ∈ (rscPMF A q hcard H₀).support,
      coarsestStableColoringRefining A H₀ ≤ K ∧ K ≤ H₀ := by
  classical
  suffices h : ∀ d : ℕ, ∀ H : Setoid V, Fintype.card V - blocks H = d →
      ∀ K ∈ (rscPMF A q hcard H).support,
        coarsestStableColoringRefining A H ≤ K ∧ K ≤ H from
    h (Fintype.card V - blocks H₀) H₀ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro H hd K hK
    rw [rscPMF_eq, PMF.mem_support_bind_iff] at hK
    rcases hK with ⟨v, _, hv⟩
    by_cases hst : refineStep A q H v = H
    · simp only [hst, ↓reduceIte, PMF.mem_support_pure_iff] at hv
      rw [hv]
      exact ⟨coarsestStableColoringRefining_le A H, le_rfl⟩
    · simp only [hst, ↓reduceIte] at hv
      set H' := refineStep A q H v
      have hle : H' ≤ H := refineStep_le A q H v
      have hlt : H' < H := lt_of_le_of_ne hle hst
      have hblt : blocks H < blocks H' := blocks_lt_of_lt hlt
      have hble : blocks H' ≤ Fintype.card V := by
        simpa only [Nat.card_eq_fintype_card] using blocks_le_card H'
      have hd' : Fintype.card V - blocks H' < d := by omega
      obtain ⟨hlo', hhi'⟩ := ih (Fintype.card V - blocks H') hd' H' rfl K hv
      have hloH : coarsestStableColoringRefining A H ≤ H' :=
        coarsestStableColoringRefining_le_refineStep A q
          (coarsestStableColoringRefining_le A H) v
      have heq := coarsestStableColoringRefining_eq_of_between A hloH hle
      exact ⟨heq ▸ hlo', hhi'.trans hle⟩

/-- Helper expressing the real-valued probability of an event under `p.bind f` as a finite sum
(valid for any target type `β`, without requiring `Fintype β`). -/
theorem toOuterMeasure_bind_toReal {α β : Type*} [Fintype α]
    (p : PMF α) (f : α → PMF β) (E : Set β) :
    ((p.bind f).toOuterMeasure E).toReal =
      ∑ a : α, (p a).toReal * ((f a).toOuterMeasure E).toReal := by
  have h1 : (p.bind f).toOuterMeasure E = ∑ a : α, p a * (f a).toOuterMeasure E := by
    rw [toOuterMeasure_eq_tsum_mul_indicator, tsum_bind_mul]
    simp_rw [← toOuterMeasure_eq_tsum_mul_indicator]
    exact tsum_fintype _
  rw [h1, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  · intro a _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top p a) (toOuterMeasure_ne_top (f a) E)

/-- Per-iteration error probability bound (`main.tex:517, 865-878`): if `H` is not a stable
coloring of `(V, A)`, `n ≤ 2^(q/2)`, all row sums are bounded by `2^(q/2)`, and `q ≥ 64`, then a
single iteration of Algorithm 1 fails to strictly refine `H` with probability at most
`(5 / 3) * 2^(-q/2)` (which is `≤ 10⁻⁹`). -/
theorem rsc_single_step_stall_prob_le (A : Matrix V V ℕ) {q : ℕ} (hq : 64 ≤ q)
    (hn : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hrow : ∀ i : V, ((∑ l : V, A i l : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hcard : Fintype.card V ≤ 2 ^ q) {H : Setoid V} (hnot : ¬ IsStableColoring A H) :
    ((uniformBlockEmb H q hcard).toOuterMeasure { v | refineStep A q H v = H }).toReal ≤
      (5 / 3 : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / 2)) := by
  classical
  have : NeZero (2 ^ q) := ⟨by positivity⟩
  have : Nonempty (Quotient H ↪ ZMod (2 ^ q)) := nonempty_embedding_zmod H q hcard
  rw [isStableColoring_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨i, j, hij, b₀, hne⟩
  have : Nonempty V := ⟨i⟩
  have : Nonempty (Quotient H) := ⟨Quotient.mk H i⟩
  set k : ℕ := Fintype.card (Quotient H)
  have hk1 : 1 ≤ k := Fintype.card_pos
  have hk_le_n : k ≤ Fintype.card V := by
    change Fintype.card (Quotient H) ≤ Fintype.card V
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact blocks_le_card H
  have hsqrt_eq : Real.sqrt ((2 ^ q : ℕ) : ℝ) = (2 : ℝ) ^ ((q : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  have hk2 : (k : ℝ) ≤ Real.sqrt ((2 ^ q : ℕ) : ℝ) := by
    rw [hsqrt_eq]
    exact (Nat.cast_le.mpr hk_le_n).trans hn
  let coeff : Quotient H → ℤ := fun b ↦ (blockWeight A H i b : ℤ) - (blockWeight A H j b : ℤ)
  have hmulVec_eq : ∀ (v : Quotient H → ZMod (2 ^ q)) (u : V),
      ((A.map (Nat.cast : ℕ → ZMod (2 ^ q))) *ᵥ fun l ↦ v (Quotient.mk H l)) u =
        ∑ b : Quotient H, (blockWeight A H u b : ZMod (2 ^ q)) * v b := by
    intro v u
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    calc
      ∑ l : V, (A u l : ZMod (2 ^ q)) * v (Quotient.mk H l)
          = ∑ b : Quotient H,
              ∑ l ∈ Finset.univ.filter (fun l : V ↦ Quotient.mk H l = b),
                (A u l : ZMod (2 ^ q)) * v (Quotient.mk H l) :=
            (Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
              (fun l _ ↦ Finset.mem_univ _) _).symm
      _ = ∑ b : Quotient H, (blockWeight A H u b : ZMod (2 ^ q)) * v b := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [blockWeight_eq_sum_filter, Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]
  have hstall_root : ∀ v : Quotient H ↪ ZMod (2 ^ q),
      refineStep A q H v = H → ∑ b : Quotient H, (coeff b : ZMod (2 ^ q)) * v b = 0 := by
    intro v hv
    have hrel : (refineStep A q H v) i j := hv.symm ▸ hij
    have hz : ((A.map (Nat.cast : ℕ → ZMod (2 ^ q))) *ᵥ fun l ↦ v (Quotient.mk H l)) i =
        ((A.map (Nat.cast : ℕ → ZMod (2 ^ q))) *ᵥ fun l ↦ v (Quotient.mk H l)) j := hrel.2
    rw [hmulVec_eq v i, hmulVec_eq v j] at hz
    have hsub :
        (∑ b : Quotient H, (blockWeight A H i b : ZMod (2 ^ q)) * v b) -
          (∑ b : Quotient H, (blockWeight A H j b : ZMod (2 ^ q)) * v b) = 0 :=
      sub_eq_zero.mpr hz
    rw [← Finset.sum_sub_distrib] at hsub
    simpa only [coeff, Int.cast_sub, Int.cast_natCast, sub_mul] using hsub
  have hcard_stall :
      (Finset.univ.filter fun v : Quotient H ↪ ZMod (2 ^ q) ↦ refineStep A q H v = H).card ≤
        coeffGcd coeff (2 ^ q) * (2 ^ q) ^ (k - 1) := by
    rw [← card_linearPolyRoots_zmod coeff (2 ^ q), Nat.card_eq_fintype_card]
    have hfin : (Finset.univ.filter fun v : Quotient H ↪ ZMod (2 ^ q) ↦ refineStep A q H v = H).card
        ≤ (Finset.univ : Finset { x : Quotient H → ZMod (2 ^ q) //
            ∑ b : Quotient H, (coeff b : ZMod (2 ^ q)) * x b = 0 }).card := by
      refine Finset.card_le_card_of_injOn
        (fun v ↦ if h : refineStep A q H v = H then ⟨v, hstall_root v h⟩ else ⟨0, by simp⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_
      intro v₁ hv₁ v₂ hv₂ heq
      have h1 : refineStep A q H v₁ = H := (Finset.mem_filter.mp hv₁).2
      have h2 : refineStep A q H v₂ = H := (Finset.mem_filter.mp hv₂).2
      dsimp only at heq
      simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at heq
      exact DFunLike.coe_injective heq
    simpa only [Finset.card_univ] using hfin
  have hcoeff_ne : coeff b₀ ≠ 0 := by
    intro h0
    apply hne
    have : (blockWeight A H i b₀ : ℤ) = (blockWeight A H j b₀ : ℤ) := sub_eq_zero.mp h0
    exact_mod_cast this
  have habs_pos : 0 < (coeff b₀).natAbs := Int.natAbs_pos.mpr hcoeff_ne
  have hgcd_le : coeffGcd coeff (2 ^ q) ≤ (coeff b₀).natAbs :=
    Nat.le_of_dvd habs_pos ((coeffGcd_dvd_gcd_single coeff (2 ^ q) b₀).trans (Nat.gcd_dvd_left _ _))
  have habs_le : ((coeff b₀).natAbs : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2) := by
    have hi_le : ((blockWeight A H i b₀ : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2) :=
      (Nat.cast_le.mpr (blockWeight_le_rowSum A H i b₀)).trans (hrow i)
    have hj_le : ((blockWeight A H j b₀ : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2) :=
      (Nat.cast_le.mpr (blockWeight_le_rowSum A H j b₀)).trans (hrow j)
    have hnat : (coeff b₀).natAbs ≤ max (blockWeight A H i b₀) (blockWeight A H j b₀) := by
      simp only [coeff]
      omega
    exact (Nat.cast_le.mpr hnat).trans (by
      rw [Nat.cast_max]
      exact max_le hi_le hj_le)
  have hgcd_real : (coeffGcd coeff (2 ^ q) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2) :=
    (Nat.cast_le.mpr hgcd_le).trans habs_le
  have hprob : ((uniformBlockEmb H q hcard).toOuterMeasure
      { v | refineStep A q H v = H }).toReal =
      ((Finset.univ.filter fun v : Quotient H ↪ ZMod (2 ^ q) ↦ refineStep A q H v = H).card : ℝ) /
        (wp (2 ^ q) k : ℝ) := by
    rw [uniformBlockEmb_eq_uniformOfFintype, toOuterMeasure_uniformOfFintype_toReal,
      card_embedding_zmod]
    rfl
  rw [hprob]
  have hb := lemma_birthday_bound hq hk1 hk2
  have hr_pos : (0 : ℝ) < ((2 ^ q : ℕ) : ℝ) := by positivity
  have hrk_pos : (0 : ℝ) < ((2 ^ q : ℕ) : ℝ) ^ k := pow_pos hr_pos k
  have hwp_ge : (3 / 5 : ℝ) * ((2 ^ q : ℕ) : ℝ) ^ k ≤ (wp (2 ^ q) k : ℝ) := by
    rwa [le_div_iff₀ hrk_pos] at hb
  have hnum_le :
      ((Finset.univ.filter fun v : Quotient H ↪ ZMod (2 ^ q) ↦ refineStep A q H v = H).card : ℝ) ≤
        (2 : ℝ) ^ ((q : ℝ) / 2) * ((2 ^ q : ℕ) : ℝ) ^ (k - 1) := by
    have hc : ((Finset.univ.filter fun v : Quotient H ↪ ZMod (2 ^ q) ↦
        refineStep A q H v = H).card : ℝ) ≤
        (coeffGcd coeff (2 ^ q) : ℝ) * ((2 ^ q : ℕ) : ℝ) ^ (k - 1) := by
      exact_mod_cast hcard_stall
    exact hc.trans (mul_le_mul_of_nonneg_right hgcd_real (by positivity))
  have hpow_k : ((2 ^ q : ℕ) : ℝ) ^ k = ((2 ^ q : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
  have hdiv_rpow : (2 : ℝ) ^ ((q : ℝ) / 2) / ((2 ^ q : ℕ) : ℝ) = (2 : ℝ) ^ (-((q : ℝ) / 2)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  calc
    ((Finset.univ.filter fun v : Quotient H ↪ ZMod (2 ^ q) ↦ refineStep A q H v = H).card : ℝ) /
        (wp (2 ^ q) k : ℝ)
        ≤ ((2 : ℝ) ^ ((q : ℝ) / 2) * ((2 ^ q : ℕ) : ℝ) ^ (k - 1)) /
            ((3 / 5 : ℝ) * ((2 ^ q : ℕ) : ℝ) ^ k) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hwp_ge
    _ = (5 / 3 : ℝ) * ((2 : ℝ) ^ ((q : ℝ) / 2) / ((2 ^ q : ℕ) : ℝ)) := by
          rw [hpow_k]
          have hne_pow : ((2 ^ q : ℕ) : ℝ) ^ (k - 1) ≠ 0 := (pow_pos hr_pos _).ne'
          field_simp [hr_pos.ne', hne_pow]
    _ = (5 / 3 : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / 2)) := by rw [hdiv_rpow]

/-- Bernoulli upper bound `1 - (1 - ε)^d ≤ d * ε` for `0 ≤ ε ≤ 1`. -/
private theorem one_sub_pow_le_mul {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (d : ℕ) :
    1 - (1 - ε) ^ d ≤ (d : ℝ) * ε := by
  induction d with
  | zero => simp
  | succ d ih =>
    push_cast
    have hpow0 : 0 ≤ (1 - ε) ^ d := pow_nonneg (by linarith) d
    have hpow1 : (1 - ε) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ]
    nlinarith

/-- Theorem 1 (Randomized Stable Coloring — sharp repaired error probability, `thm:rsc`,
`main.tex:289-297`): under `n ≤ 2^(q/2)`, row sums `≤ 2^(q/2)`, and `q ≥ 64`, Algorithm 1 fails to
return the coarsest stable coloring `H*` refining `H₀` with probability at most
`1 - (1 - ε)^d ≤ d * ε ≤ (n - 1) * 10⁻⁹`, where `ε = (5 / 3) * 2^(-q/2)` and
`d = blocks H* - blocks H₀`. -/
theorem thm_rsc_error_prob_le_sharp (A : Matrix V V ℕ) {q : ℕ} (hq : 64 ≤ q)
    (hn : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hrow : ∀ i : V, ((∑ l : V, A i l : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hcard : Fintype.card V ≤ 2 ^ q) (H₀ : Setoid V) :
    let Hstar := coarsestStableColoringRefining A H₀
    let ε := (5 / 3 : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / 2))
    ((rscPMF A q hcard H₀).toOuterMeasure { K | K ≠ Hstar }).toReal ≤
      1 - (1 - ε) ^ (blocks Hstar - blocks H₀) ∧
    ((rscPMF A q hcard H₀).toOuterMeasure { K | K ≠ Hstar }).toReal ≤
      ((blocks Hstar - blocks H₀ : ℕ) : ℝ) * ε ∧
    ((rscPMF A q hcard H₀).toOuterMeasure { K | K ≠ Hstar }).toReal ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) * (10 : ℝ) ^ (-9 : ℤ) := by
  classical
  set Hstar := coarsestStableColoringRefining A H₀
  set ε := (5 / 3 : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / 2))
  have hε0 : 0 ≤ ε := by positivity
  have hε_ten : ε ≤ (10 : ℝ) ^ (-9 : ℤ) := five_thirds_two_pow_neg_half_le hq
  have hε1 : ε ≤ 1 := hε_ten.trans (by norm_num)
  have hmain : ∀ d : ℕ, ∀ H : Setoid V,
      Hstar ≤ H → H ≤ H₀ → blocks Hstar - blocks H = d →
      ((rscPMF A q hcard H).toOuterMeasure { K | K ≠ Hstar }).toReal ≤ 1 - (1 - ε) ^ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro H hlo hhi hd
      by_cases hst : IsStableColoring A H
      · have hEq : H = Hstar :=
          le_antisymm (le_coarsestStableColoringRefining A hhi hst) hlo
        rw [rscPMF_of_isStableColoring A q hcard hst, hEq]
        have hzero : ((PMF.pure Hstar).toOuterMeasure { K | K ≠ Hstar }).toReal = 0 := by
          rw [PMF.toOuterMeasure_pure_apply]
          simp
        rw [hzero]
        have : (1 - ε) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        linarith
      · have hne : H ≠ Hstar := fun h ↦
          hst (h ▸ isStableColoring_coarsestStableColoringRefining A H₀)
        have hlt : Hstar < H := lt_of_le_of_ne hlo hne.symm
        have hblt : blocks H < blocks Hstar := blocks_lt_of_lt hlt
        have hdpos : 1 ≤ d := by omega
        have : NeZero (2 ^ q) := ⟨by positivity⟩
        have : Nonempty (Quotient H ↪ ZMod (2 ^ q)) := nonempty_embedding_zmod H q hcard
        rw [rscPMF_eq, toOuterMeasure_bind_toReal]
        let p : ℝ := ((uniformBlockEmb H q hcard).toOuterMeasure
          { v | refineStep A q H v = H }).toReal
        have hp_le : p ≤ ε := rsc_single_step_stall_prob_le A hq hn hrow hcard hst
        have hstep : ∀ v : Quotient H ↪ ZMod (2 ^ q),
            ((if refineStep A q H v = H then PMF.pure H
              else rscPMF A q hcard (refineStep A q H v)).toOuterMeasure { K | K ≠ Hstar }).toReal
            ≤ if refineStep A q H v = H then (1 : ℝ) else 1 - (1 - ε) ^ (d - 1) := by
          intro v
          by_cases hv : refineStep A q H v = H
          · simp only [hv, ↓reduceIte]
            rw [PMF.toOuterMeasure_pure_apply]
            simp [hne]
          · simp only [hv, ↓reduceIte]
            set H' := refineStep A q H v
            have hle' : H' ≤ H := refineStep_le A q H v
            have hlt' : H' < H := lt_of_le_of_ne hle' hv
            have hblt' : blocks H < blocks H' := blocks_lt_of_lt hlt'
            have hlo' : Hstar ≤ H' := coarsestStableColoringRefining_le_refineStep A q hlo v
            have hble' : blocks H' ≤ blocks Hstar := blocks_le_of_le hlo'
            have hd'_lt : blocks Hstar - blocks H' < d := by omega
            have hd'_le : blocks Hstar - blocks H' ≤ d - 1 := by omega
            have hih := ih (blocks Hstar - blocks H') hd'_lt H' hlo' (hle'.trans hhi) rfl
            have hpow_mono : (1 - ε) ^ (d - 1) ≤ (1 - ε) ^ (blocks Hstar - blocks H') :=
              pow_le_pow_of_le_one (by linarith) (by linarith) hd'_le
            linarith
        have hsum_le :
            ∑ v : Quotient H ↪ ZMod (2 ^ q),
              (uniformBlockEmb H q hcard v).toReal *
                ((if refineStep A q H v = H then PMF.pure H
                  else rscPMF A q hcard (refineStep A q H v)).toOuterMeasure
                  { K | K ≠ Hstar }).toReal
            ≤ ∑ v : Quotient H ↪ ZMod (2 ^ q),
              (uniformBlockEmb H q hcard v).toReal *
                (if refineStep A q H v = H then (1 : ℝ) else 1 - (1 - ε) ^ (d - 1)) := by
          refine Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (hstep v) ENNReal.toReal_nonneg
        have hsum_eval :
            ∑ v : Quotient H ↪ ZMod (2 ^ q),
              (uniformBlockEmb H q hcard v).toReal *
                (if refineStep A q H v = H then (1 : ℝ) else 1 - (1 - ε) ^ (d - 1)) =
              p + (1 - p) * (1 - (1 - ε) ^ (d - 1)) := by
          have hp_eq : p = ∑ v : Quotient H ↪ ZMod (2 ^ q),
              (uniformBlockEmb H q hcard v).toReal *
                (if refineStep A q H v = H then (1 : ℝ) else 0) :=
            toOuterMeasure_toReal_eq_sum_ite _ _
          have h1_eq : ∑ v : Quotient H ↪ ZMod (2 ^ q),
              (uniformBlockEmb H q hcard v).toReal = 1 :=
            sum_toReal (uniformBlockEmb H q hcard)
          have hsplit : ∀ v : Quotient H ↪ ZMod (2 ^ q),
              (uniformBlockEmb H q hcard v).toReal *
                (if refineStep A q H v = H then (1 : ℝ) else 1 - (1 - ε) ^ (d - 1)) =
              (uniformBlockEmb H q hcard v).toReal * (1 - (1 - ε) ^ (d - 1)) +
              (uniformBlockEmb H q hcard v).toReal *
                (if refineStep A q H v = H then (1 : ℝ) else 0) * (1 - ε) ^ (d - 1) := by
            intro v
            split_ifs <;> ring
          simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, h1_eq, ← hp_eq]
          ring
        have hpow_d : (1 - ε) ^ d = (1 - ε) * (1 - ε) ^ (d - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hdpos, pow_succ']
        have hpow_nonneg : 0 ≤ (1 - ε) ^ (d - 1) := pow_nonneg (by linarith) _
        have hfinal : p + (1 - p) * (1 - (1 - ε) ^ (d - 1)) ≤ 1 - (1 - ε) ^ d := by
          rw [hpow_d]
          nlinarith
        exact hsum_le.trans (hsum_eval.le.trans hfinal)
  have h1 := hmain (blocks Hstar - blocks H₀) H₀ (coarsestStableColoringRefining_le A H₀) le_rfl rfl
  have h2 : ((rscPMF A q hcard H₀).toOuterMeasure { K | K ≠ Hstar }).toReal ≤
      ((blocks Hstar - blocks H₀ : ℕ) : ℝ) * ε :=
    h1.trans (one_sub_pow_le_mul hε0 hε1 _)
  have h3 : ((rscPMF A q hcard H₀).toOuterMeasure { K | K ≠ Hstar }).toReal ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) * (10 : ℝ) ^ (-9 : ℤ) := by
    have hd_le : blocks Hstar - blocks H₀ ≤ Fintype.card V - 1 := by
      by_cases hV : Nonempty V
      · have hb1 : 1 ≤ blocks H₀ := blocks_pos H₀
        have hb2 : blocks Hstar ≤ Fintype.card V := by
          simpa only [Nat.card_eq_fintype_card] using blocks_le_card Hstar
        omega
      · have : IsEmpty V := not_nonempty_iff.mp hV
        have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero
        have hb0 : blocks Hstar = 0 := by
          have := blocks_le_card Hstar
          rw [Nat.card_eq_fintype_card, hcard0] at this
          omega
        omega
    have hstep1 : ((blocks Hstar - blocks H₀ : ℕ) : ℝ) * ε ≤
        ((Fintype.card V - 1 : ℕ) : ℝ) * ε :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd_le) hε0
    have hstep2 : ((Fintype.card V - 1 : ℕ) : ℝ) * ε ≤
        ((Fintype.card V - 1 : ℕ) : ℝ) * (10 : ℝ) ^ (-9 : ℤ) :=
      mul_le_mul_of_nonneg_left hε_ten (Nat.cast_nonneg _)
    exact h2.trans (hstep1.trans hstep2)
  exact ⟨h1, h2, h3⟩

/-- Precision threshold under which Algorithm 1 achieves overall error probability `≤ 10⁻⁹`:
when `(n - 1) * (5 / 3) * 2^(-q/2) ≤ 10⁻⁹`, the error probability of `rscPMF` is at most
`10⁻⁹`. -/
theorem thm_rsc_error_prob_le_ten_neg_nine_of_precision (A : Matrix V V ℕ) {q : ℕ} (hq : 64 ≤ q)
    (hn : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hrow : ∀ i : V, ((∑ l : V, A i l : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hcard : Fintype.card V ≤ 2 ^ q)
    (hprec : ((Fintype.card V - 1 : ℕ) : ℝ) * ((5 / 3 : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / 2))) ≤
      (10 : ℝ) ^ (-9 : ℤ))
    (H₀ : Setoid V) :
    ((rscPMF A q hcard H₀).toOuterMeasure
      { K | K ≠ coarsestStableColoringRefining A H₀ }).toReal ≤ (10 : ℝ) ^ (-9 : ℤ) := by
  have h := (thm_rsc_error_prob_le_sharp A hq hn hrow hcard H₀).2.1
  have hd_le : blocks (coarsestStableColoringRefining A H₀) - blocks H₀ ≤ Fintype.card V - 1 := by
    by_cases hV : Nonempty V
    · have hb1 : 1 ≤ blocks H₀ := blocks_pos H₀
      have hb2 : blocks (coarsestStableColoringRefining A H₀) ≤ Fintype.card V := by
        simpa only [Nat.card_eq_fintype_card] using
          blocks_le_card (coarsestStableColoringRefining A H₀)
      omega
    · have : IsEmpty V := not_nonempty_iff.mp hV
      have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero
      have hb0 : blocks (coarsestStableColoringRefining A H₀) = 0 := by
        have := blocks_le_card (coarsestStableColoringRefining A H₀)
        rw [Nat.card_eq_fintype_card, hcard0] at this
        omega
      omega
  have hε0 : (0 : ℝ) ≤ (5 / 3 : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / 2)) := by positivity
  exact h.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd_le) hε0).trans hprec)

end RSCAlgorithm

section RSCComplexity

variable {V : Type*} [Fintype V]

/-- Ceiling base-2 logarithm clamped below at `1` (so `n * log2Ceil n` represents the standard
`Θ(n log n)` sorting work without degenerate zero values at `n ≤ 1`). -/
def log2Ceil (n : ℕ) : ℕ :=
  Nat.clog 2 (max n 2)

/-- `log2Ceil n` is always at least `1`. -/
theorem one_le_log2Ceil (n : ℕ) : 1 ≤ log2Ceil n := by
  unfold log2Ceil
  have h2 : 2 ≤ max n 2 := le_max_right n 2
  have h1 : 1 < max n 2 := lt_of_lt_of_le (by norm_num) h2
  exact Nat.clog_pos (by norm_num) h1

/-- `log2Ceil` is monotone in `n`. -/
@[gcongr]
theorem log2Ceil_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : log2Ceil n₁ ≤ log2Ceil n₂ :=
  Nat.clog_mono_right 2 (max_le_max_right 2 h)

/-- Upper-bound characterization of `log2Ceil n`: `log2Ceil n ≤ k ↔ max n 2 ≤ 2 ^ k`. -/
theorem log2Ceil_le_iff {n k : ℕ} : log2Ceil n ≤ k ↔ max n 2 ≤ 2 ^ k :=
  Nat.clog_le_iff_le_pow (by norm_num)

/-- Expected number of uniform draws before obtaining an injective `k`-tuple in `ZMod (2^q)`. -/
noncomputable def expectedRejectionDraws (k q : ℕ) : ℝ :=
  (((2 ^ q : ℕ) : ℝ) ^ k) / (wp (2 ^ q) k : ℝ)

/-- `expectedRejectionDraws k q` is always nonnegative. -/
theorem expectedRejectionDraws_nonneg (k q : ℕ) : 0 ≤ expectedRejectionDraws k q := by
  unfold expectedRejectionDraws
  positivity

/-- Under the hypotheses of Appendix Lemma 2, `expectedRejectionDraws k q ≤ 5 / 3 < 2`. -/
theorem expectedRejectionDraws_le_five_thirds {k q : ℕ} (hq : 64 ≤ q) (hk1 : 1 ≤ k)
    (hk2 : (k : ℝ) ≤ Real.sqrt ((2 ^ q : ℕ) : ℝ)) :
    expectedRejectionDraws k q ≤ 5 / 3 :=
  expected_rejection_draws_le_two hq hk1 hk2

/-- Exact expected number of while-loop iterations of Algorithm 1 (`alg:rsc`) starting from `H`. -/
noncomputable def rscExpectedIters (A : Matrix V V ℕ) (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q)
    (H : Setoid V) : ℝ :=
  1 + ∑' v : Quotient H ↪ ZMod (2 ^ q),
    (uniformBlockEmb H q hcard v).toReal *
      @dite _ (refineStep A q H v = H) (Classical.propDecidable _)
        (fun _ ↦ (0 : ℝ))
        (fun _h ↦ rscExpectedIters A q hcard (refineStep A q H v))
termination_by Fintype.card V - blocks H
decreasing_by
  have hlt : refineStep A q H v < H := lt_of_le_of_ne (refineStep_le A q H v) _h
  have hblt : blocks H < blocks (refineStep A q H v) := blocks_lt_of_lt hlt
  have hble : blocks (refineStep A q H v) ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using blocks_le_card (refineStep A q H v)
  omega

/-- Exact expected total number of rejection-sampling draws across Algorithm 1 (`alg:rsc`). -/
noncomputable def rscExpectedDraws (A : Matrix V V ℕ) (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q)
    (H : Setoid V) : ℝ :=
  expectedRejectionDraws (blocks H) q + ∑' v : Quotient H ↪ ZMod (2 ^ q),
    (uniformBlockEmb H q hcard v).toReal *
      @dite _ (refineStep A q H v = H) (Classical.propDecidable _)
        (fun _ ↦ (0 : ℝ))
        (fun _h ↦ rscExpectedDraws A q hcard (refineStep A q H v))
termination_by Fintype.card V - blocks H
decreasing_by
  have hlt : refineStep A q H v < H := lt_of_le_of_ne (refineStep_le A q H v) _h
  have hblt : blocks H < blocks (refineStep A q H v) := blocks_lt_of_lt hlt
  have hble : blocks (refineStep A q H v) ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using blocks_le_card (refineStep A q H v)
  omega

/-- Expected single-iteration operation count of Algorithm 1 (`main.tex:886`): each rejection
trial samples `n` entries and checks `|H|` distinct values by sorting in `n * log2Ceil n` steps,
followed by sparse matrix-vector multiplication (`m + n`) and lexicographic sorting
(`n * log2Ceil n`). -/
noncomputable def rscIterWork (n m q k : ℕ) : ℝ :=
  expectedRejectionDraws k q * ((n : ℝ) + (n : ℝ) * (log2Ceil n : ℝ)) +
    ((m : ℝ) + (n : ℝ) + (n : ℝ) * (log2Ceil n : ℝ))

/-- Exact expected worst-case operation count of Algorithm 1 (`alg:rsc`) starting from `H`. -/
noncomputable def rscExpectedTime (A : Matrix V V ℕ) (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q)
    (H : Setoid V) : ℝ :=
  rscIterWork (Fintype.card V) (nonzeroCount A) q (blocks H) +
    ∑' v : Quotient H ↪ ZMod (2 ^ q),
      (uniformBlockEmb H q hcard v).toReal *
        @dite _ (refineStep A q H v = H) (Classical.propDecidable _)
          (fun _ ↦ (0 : ℝ))
          (fun _h ↦ rscExpectedTime A q hcard (refineStep A q H v))
termination_by Fintype.card V - blocks H
decreasing_by
  have hlt : refineStep A q H v < H := lt_of_le_of_ne (refineStep_le A q H v) _h
  have hblt : blocks H < blocks (refineStep A q H v) := blocks_lt_of_lt hlt
  have hble : blocks (refineStep A q H v) ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using blocks_le_card (refineStep A q H v)
  omega

/-- Space complexity of Algorithm 1 (`main.tex:886`): sparse adjacency matrix (`m` entries) plus
four length-`n` vectors encoding `H`, `H'`, `w`, and `z`. -/
noncomputable def rscSpace (A : Matrix V V ℕ) : ℕ :=
  nonzeroCount A + 4 * Fintype.card V

/-- When `refineStep A q K v ≠ K`, the remaining block gap `|V| - blocks (refineStep A q K v)`
strictly decreases relative to `|V| - blocks K`. -/
private theorem card_sub_blocks_refineStep_lt (A : Matrix V V ℕ) (q : ℕ) (K : Setoid V)
    (v : Quotient K ↪ ZMod (2 ^ q)) (hv : refineStep A q K v ≠ K) :
    Fintype.card V - blocks (refineStep A q K v) < Fintype.card V - blocks K := by
  have hlt : refineStep A q K v < K := lt_of_le_of_ne (refineStep_le A q K v) hv
  have hblt : blocks K < blocks (refineStep A q K v) := blocks_lt_of_lt hlt
  have hble : blocks (refineStep A q K v) ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using blocks_le_card (refineStep A q K v)
  omega

/-- Expected number of while-loop iterations of Algorithm 1 is at most `|V| - blocks H + 1` (and
hence at most `|V|` whenever `V` is nonempty). -/
theorem rscExpectedIters_le (A : Matrix V V ℕ) (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q)
    (H : Setoid V) :
    rscExpectedIters A q hcard H ≤ ((Fintype.card V - blocks H + 1 : ℕ) : ℝ) := by
  classical
  suffices h : ∀ d : ℕ, ∀ K : Setoid V, Fintype.card V - blocks K = d →
      rscExpectedIters A q hcard K ≤ ((d + 1 : ℕ) : ℝ) from
    h (Fintype.card V - blocks H) H rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro K hd
    rw [rscExpectedIters]
    have : NeZero (2 ^ q) := ⟨by positivity⟩
    have : Nonempty (Quotient K ↪ ZMod (2 ^ q)) := nonempty_embedding_zmod K q hcard
    rw [tsum_fintype]
    have hsum :
        ∑ v : Quotient K ↪ ZMod (2 ^ q),
          (uniformBlockEmb K q hcard v).toReal *
            @dite _ (refineStep A q K v = K) (Classical.propDecidable _)
              (fun _ ↦ (0 : ℝ))
              (fun _ ↦ rscExpectedIters A q hcard (refineStep A q K v)) ≤ (d : ℝ) := by
      refine sum_mul_le _ _ (d : ℝ) fun v ↦ ?_
      by_cases hv : refineStep A q K v = K
      · simp only [hv, ↓reduceDIte]
        exact Nat.cast_nonneg d
      · simp only [hv, ↓reduceDIte]
        have hd' : Fintype.card V - blocks (refineStep A q K v) < d :=
          hd ▸ card_sub_blocks_refineStep_lt A q K v hv
        exact (ih _ hd' _ rfl).trans (Nat.cast_le.mpr hd')
    push_cast
    linarith

/-- Nonnegativity of `rscExpectedTime`. -/
theorem rscExpectedTime_nonneg (A : Matrix V V ℕ) (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q)
    (H : Setoid V) :
    0 ≤ rscExpectedTime A q hcard H := by
  classical
  suffices h : ∀ d : ℕ, ∀ K : Setoid V, Fintype.card V - blocks K = d →
      0 ≤ rscExpectedTime A q hcard K from
    h (Fintype.card V - blocks H) H rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro K hd
    rw [rscExpectedTime]
    have : NeZero (2 ^ q) := ⟨by positivity⟩
    rw [tsum_fintype]
    have hwork : 0 ≤ rscIterWork (Fintype.card V) (nonzeroCount A) q (blocks K) := by
      unfold rscIterWork expectedRejectionDraws
      positivity
    have hsum : 0 ≤ ∑ v : Quotient K ↪ ZMod (2 ^ q),
        (uniformBlockEmb K q hcard v).toReal *
          @dite _ (refineStep A q K v = K) (Classical.propDecidable _)
            (fun _ ↦ (0 : ℝ))
            (fun _ ↦ rscExpectedTime A q hcard (refineStep A q K v)) := by
      refine Finset.sum_nonneg fun v _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
      by_cases hv : refineStep A q K v = K
      · simp only [hv, ↓reduceDIte, le_refl]
      · simp only [hv, ↓reduceDIte]
        have hlt : refineStep A q K v < K := lt_of_le_of_ne (refineStep_le A q K v) hv
        have hblt : blocks K < blocks (refineStep A q K v) := blocks_lt_of_lt hlt
        have hble : blocks (refineStep A q K v) ≤ Fintype.card V := by
          simpa only [Nat.card_eq_fintype_card] using blocks_le_card (refineStep A q K v)
        exact ih _ (by omega) _ rfl
    linarith

/-- Expected total number of rejection-sampling draws across Algorithm 1 is at most
`(5 / 3) * (|V| - blocks H + 1) ≤ 2 * |V|` (`main.tex:886`). -/
theorem rscExpectedDraws_le (A : Matrix V V ℕ) [Nonempty V] {q : ℕ} (hq : 64 ≤ q)
    (hn : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hcard : Fintype.card V ≤ 2 ^ q) (H : Setoid V) :
    rscExpectedDraws A q hcard H ≤ (5 / 3 : ℝ) * (Fintype.card V : ℝ) := by
  classical
  have hsqrt_eq : Real.sqrt ((2 ^ q : ℕ) : ℝ) = (2 : ℝ) ^ ((q : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  have hmain : ∀ d : ℕ, ∀ K : Setoid V, Fintype.card V - blocks K = d →
      rscExpectedDraws A q hcard K ≤ (5 / 3 : ℝ) * ((d + 1 : ℕ) : ℝ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro K hd
      rw [rscExpectedDraws]
      have : NeZero (2 ^ q) := ⟨by positivity⟩
      have : Nonempty (Quotient K ↪ ZMod (2 ^ q)) := nonempty_embedding_zmod K q hcard
      rw [tsum_fintype]
      have hk1 : 1 ≤ blocks K := blocks_pos K
      have hk_le_n : blocks K ≤ Fintype.card V := by
        simpa only [Nat.card_eq_fintype_card] using blocks_le_card K
      have hk2 : (blocks K : ℝ) ≤ Real.sqrt ((2 ^ q : ℕ) : ℝ) := by
        rw [hsqrt_eq]
        exact (Nat.cast_le.mpr hk_le_n).trans hn
      have hdraw : expectedRejectionDraws (blocks K) q ≤ 5 / 3 :=
        expected_rejection_draws_le_two hq hk1 hk2
      have hsum :
          ∑ v : Quotient K ↪ ZMod (2 ^ q),
            (uniformBlockEmb K q hcard v).toReal *
              @dite _ (refineStep A q K v = K) (Classical.propDecidable _)
                (fun _ ↦ (0 : ℝ))
                (fun _ ↦ rscExpectedDraws A q hcard (refineStep A q K v)) ≤
            (5 / 3 : ℝ) * (d : ℝ) := by
        refine sum_mul_le _ _ ((5 / 3 : ℝ) * (d : ℝ)) fun v ↦ ?_
        by_cases hv : refineStep A q K v = K
        · simp only [hv, ↓reduceDIte]
          positivity
        · simp only [hv, ↓reduceDIte]
          have hd' : Fintype.card V - blocks (refineStep A q K v) < d :=
            hd ▸ card_sub_blocks_refineStep_lt A q K v hv
          exact (ih _ hd' _ rfl).trans
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd') (by norm_num))
      push_cast
      linarith
  have hb1 : 1 ≤ blocks H := blocks_pos H
  have hble : blocks H ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using blocks_le_card H
  have hle : Fintype.card V - blocks H + 1 ≤ Fintype.card V := by omega
  exact (hmain _ H rfl).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (by norm_num))

/-- Gap-sensitive bound on `rscExpectedTime` (`main.tex:295-296, 885-886`): starting from `H`,
Algorithm 1 takes at most `(|V| - blocks H + 1) * (m + 6 * n * ⌈log₂ n⌉)` expected operations. -/
theorem rscExpectedTime_le_gap (A : Matrix V V ℕ) [Nonempty V] {q : ℕ} (hq : 64 ≤ q)
    (hn : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hcard : Fintype.card V ≤ 2 ^ q) (H : Setoid V) :
    rscExpectedTime A q hcard H ≤
      ((Fintype.card V - blocks H + 1 : ℕ) : ℝ) *
        ((nonzeroCount A : ℝ) + 6 * (Fintype.card V : ℝ) * (log2Ceil (Fintype.card V) : ℝ)) := by
  classical
  have hsqrt_eq : Real.sqrt ((2 ^ q : ℕ) : ℝ) = (2 : ℝ) ^ ((q : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  set W : ℝ := (nonzeroCount A : ℝ) + 6 * (Fintype.card V : ℝ) * (log2Ceil (Fintype.card V) : ℝ)
  have hW_nonneg : 0 ≤ W := by positivity
  have hmain : ∀ d : ℕ, ∀ K : Setoid V, Fintype.card V - blocks K = d →
      rscExpectedTime A q hcard K ≤ ((d + 1 : ℕ) : ℝ) * W := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro K hd
      rw [rscExpectedTime]
      have : NeZero (2 ^ q) := ⟨by positivity⟩
      have : Nonempty (Quotient K ↪ ZMod (2 ^ q)) := nonempty_embedding_zmod K q hcard
      rw [tsum_fintype]
      have hk1 : 1 ≤ blocks K := blocks_pos K
      have hk_le_n : blocks K ≤ Fintype.card V := by
        simpa only [Nat.card_eq_fintype_card] using blocks_le_card K
      have hk2 : (blocks K : ℝ) ≤ Real.sqrt ((2 ^ q : ℕ) : ℝ) := by
        rw [hsqrt_eq]
        exact (Nat.cast_le.mpr hk_le_n).trans hn
      have hdraw : expectedRejectionDraws (blocks K) q ≤ 5 / 3 :=
        expected_rejection_draws_le_two hq hk1 hk2
      have hlog1 : (1 : ℝ) ≤ (log2Ceil (Fintype.card V) : ℝ) :=
        Nat.one_le_cast.mpr (one_le_log2Ceil _)
      have hn_le_nlog : (Fintype.card V : ℝ) ≤
          (Fintype.card V : ℝ) * (log2Ceil (Fintype.card V) : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hlog1
      have hiter : rscIterWork (Fintype.card V) (nonzeroCount A) q (blocks K) ≤ W := by
        unfold rscIterWork
        have hmul : expectedRejectionDraws (blocks K) q *
            ((Fintype.card V : ℝ) + (Fintype.card V : ℝ) * (log2Ceil (Fintype.card V) : ℝ)) ≤
            (5 / 3 : ℝ) *
            ((Fintype.card V : ℝ) + (Fintype.card V : ℝ) * (log2Ceil (Fintype.card V) : ℝ)) :=
          mul_le_mul_of_nonneg_right hdraw (by positivity)
        linarith
      have hsum :
          ∑ v : Quotient K ↪ ZMod (2 ^ q),
            (uniformBlockEmb K q hcard v).toReal *
              @dite _ (refineStep A q K v = K) (Classical.propDecidable _)
                (fun _ ↦ (0 : ℝ))
                (fun _ ↦ rscExpectedTime A q hcard (refineStep A q K v)) ≤ (d : ℝ) * W := by
        refine sum_mul_le _ _ ((d : ℝ) * W) fun v ↦ ?_
        by_cases hv : refineStep A q K v = K
        · simp only [hv, ↓reduceDIte]
          positivity
        · simp only [hv, ↓reduceDIte]
          have hd' : Fintype.card V - blocks (refineStep A q K v) < d :=
            hd ▸ card_sub_blocks_refineStep_lt A q K v hv
          exact (ih _ hd' _ rfl).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd') hW_nonneg)
      push_cast
      linarith
  exact hmain _ H rfl

/-- Theorem 1 (Expected time complexity of RSC, `thm:rsc`, `main.tex:295-296, 885-886`):
unconditionally bounded by `|V| * (m + 6 * n * ⌈log₂ n⌉)`, and hence by `7 * n * m = O(nm)`
under the paper's presentation assumption `n * ⌈log₂ n⌉ ≤ m` (`main.tex:886`). -/
theorem thm_rsc_expected_time_le (A : Matrix V V ℕ) [Nonempty V] {q : ℕ} (hq : 64 ≤ q)
    (hn : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hcard : Fintype.card V ≤ 2 ^ q) (H : Setoid V) :
    rscExpectedTime A q hcard H ≤
      (Fintype.card V : ℝ) *
        ((nonzeroCount A : ℝ) + 6 * (Fintype.card V : ℝ) * (log2Ceil (Fintype.card V) : ℝ)) := by
  have hb1 : 1 ≤ blocks H := blocks_pos H
  have hble : blocks H ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using blocks_le_card H
  have hle : Fintype.card V - blocks H + 1 ≤ Fintype.card V := by omega
  exact (rscExpectedTime_le_gap A hq hn hcard H).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity))

/-- Corollary (`main.tex:295, 886`): under `n * ⌈log₂ n⌉ ≤ m`, the expected worst-case time
complexity of Algorithm 1 is at most `7 * n * m = O(nm)`. -/
theorem thm_rsc_expected_time_le_nm (A : Matrix V V ℕ) [Nonempty V] {q : ℕ} (hq : 64 ≤ q)
    (hn : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hcard : Fintype.card V ≤ 2 ^ q)
    (hsparse : Fintype.card V * log2Ceil (Fintype.card V) ≤ nonzeroCount A) (H : Setoid V) :
    rscExpectedTime A q hcard H ≤ 7 * (Fintype.card V : ℝ) * (nonzeroCount A : ℝ) := by
  have h := thm_rsc_expected_time_le A hq hn hcard H
  have hsp : (Fintype.card V : ℝ) * (log2Ceil (Fintype.card V) : ℝ) ≤ (nonzeroCount A : ℝ) := by
    exact_mod_cast hsparse
  have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Under Footnote 1 (every node has at least one outgoing edge), `|V| ≤ nonzeroCount A`. -/
theorem card_le_nonzeroCount_of_hasOutEdge (A : Matrix V V ℕ)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) :
    Fintype.card V ≤ nonzeroCount A := by
  classical
  rw [nonzeroCount_eq_card_filter]
  choose nxt hnxt using hout
  have hinj : Function.Injective fun i : V ↦ (i, nxt i) := fun _ _ h ↦ congrArg Prod.fst h
  calc
    Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ ≤ (Finset.univ.filter fun e : V × V ↦ A e.1 e.2 ≠ 0).card := by
      refine Finset.card_le_card_of_injOn (fun i ↦ (i, nxt i)) ?_ (fun _ _ _ _ h ↦ hinj h)
      intro i _
      simp [hnxt i]

/-- Theorem 1 (Space complexity of RSC, `thm:rsc`, `main.tex:296, 886`): `rscSpace A ≤ 5 * m = O(m)`
whenever every node has at least one outgoing edge (and `m + 4 * n` unconditionally). -/
theorem thm_rsc_space_le (A : Matrix V V ℕ) (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) :
    rscSpace A ≤ 5 * nonzeroCount A := by
  have hle := card_le_nonzeroCount_of_hasOutEdge A hout
  unfold rscSpace
  omega

end RSCComplexity

end Papers.arxiv_2607_02603

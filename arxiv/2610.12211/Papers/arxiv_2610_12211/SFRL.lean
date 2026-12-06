module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazar Yueksel, "Verification with Transfer:
   Exact Information Frontiers and Their Price in Calls", arXiv:2610.12211 (v1),
   https://arxiv.org/abs/2610.12211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2610_12211.Calls
public import Papers.arxiv_2610_12211.GraphProtocolGap

import Papers.arxiv_2610_12211.SFRLCore
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Proposition 5 Upper Bound: Logarithmic Call Excess and Chromatic-Körner Bound

Formalizes the constructive upper-bound half of Proposition 5 (`\label{prop:general}`, Appendix I
`\label{app:calls}`) from `arXiv:2610.12211v1` strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- Two-point LP support reduction `two_point_coverage_entropy` and zero-error 1-point
  specialization `one_point_coverage_entropy`.
- Bounded-length binary prefix-free codes `exists_bounded_prefixFreeCode` with codeword lengths at
  most `|X| - 1` and expected length `< H₂(p) + 1`, via dead-branch stripping induction.
- Deterministic request-indexed source bank `detSourceBank` and Proposition 5 protocol upper bound
  `prop5_upper`: `E[Q] ≤ Rₙ(q, s) + log₂(Rₙ(q, s) + 1) + 5` with `IsSourceFirst`, `vdepth ≤ n`,
  and `qdepth ≤ |Θ| - 1`.
- Graph entropy corollary `prop5_Hchi_le_HK`: `H_χ(G, q) ≤ H_K(G, q) + log₂(H_K(G, q) + 1) + 4`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory

namespace Papers.arxiv_2610_12211

section BasicHelpers

private lemma toReal_pos_of_ne_zero {α : Type*} {p : PMF α} {x : α} (hx : p x ≠ 0) :
    0 < (p x).toReal :=
  ENNReal.toReal_pos hx (p.apply_ne_top x)

private lemma pmf_sum_mul_eq_one_imp {α : Type*} [Fintype α] {μ : PMF α} {g : α → ℝ}
    (hg1 : ∀ a, g a ≤ 1) (hsum : ∑ a : α, (μ a).toReal * g a = 1) {a : α} (ha : μ a ≠ 0) :
    g a = 1 := by
  have hdiff : ∑ a' : α, (μ a').toReal * (1 - g a') = 0 := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, μ.sum_toReal_eq_one, hsum, sub_self]
  have ht := (sum_eq_zero_iff_of_nonneg fun a' _ ↦
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hg1 a'))).mp hdiff a (mem_univ a)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (toReal_pos_of_ne_zero ha).ne')).symm

private lemma bernoulli_pmf_sum {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hsum : p₀ + p₁ = 1) :
    ∑ b : Bool, ENNReal.ofReal (if b then p₀ else p₁) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ by cases b <;> simp [hp₀, hp₁]),
    Fintype.sum_bool]
  simp [hsum]

end BasicHelpers

/-! ### Deterministic Request-Indexed Source Bank -/

section DeterministicBank

/-- History-independent deterministic binary source bank indexed by request labels `J`. -/
def detSourceBank {Θ J : Type*} (src : J → Θ → Bool) : FixedBank Θ J Bool where
  avail _ _ := True
  kernel _ req θ := PMF.pure (src req θ)

lemma detSourceBank_def {Θ J : Type*} (src : J → Θ → Bool) :
    detSourceBank src = ⟨fun _ _ ↦ True, fun _ req θ ↦ PMF.pure (src req θ)⟩ := by rfl

@[simp] lemma detSourceBank_avail {Θ J : Type*} (src : J → Θ → Bool)
    (tr : List (J × Bool)) (req : J) : (detSourceBank src).avail tr req := trivial

@[simp] lemma detSourceBank_kernel {Θ J : Type*} (src : J → Θ → Bool)
    (tr : List (J × Bool)) (req : J) (θ : Θ) :
    (detSourceBank src).kernel tr req θ = PMF.pure (src req θ) := by rfl

end DeterministicBank

/-! ### Two-Point LP Support Reduction and Zero-Error Selection -/

section TwoPointReduction

/-- Every distribution `pV : PMF V` has a support atom `vStar` achieving at most the `pV`-expected
value of `H`. -/
theorem exists_mem_support_le_expectation {V : Type*} [Fintype V]
    (pV : PMF V) (H : V → ℝ) :
    ∃ vStar ∈ pV.support, H vStar ≤ ∑ v : V, (pV v).toReal * H v := by
  classical
  let S : Finset V := Finset.univ.filter fun v ↦ pV v ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨v, hv⟩ := pV.support_nonempty
    exact ⟨v, mem_filter.mpr ⟨mem_univ v, (pV.mem_support_iff v).mp hv⟩⟩
  obtain ⟨vStar, hvStarS, hvStar_min⟩ := exists_min_image S H hSne
  refine ⟨vStar, (pV.mem_support_iff vStar).mpr (mem_filter.mp hvStarS).2, ?_⟩
  calc H vStar = ∑ v : V, (pV v).toReal * H vStar := by
        rw [← sum_mul, pV.sum_toReal_eq_one, one_mul]
    _ ≤ ∑ v : V, (pV v).toReal * H v := sum_le_sum fun v _ ↦ by
        by_cases hv : pV v = 0
        · simp [hv]
        · exact mul_le_mul_of_nonneg_left
            (hvStar_min v (mem_filter.mpr ⟨mem_univ v, hv⟩)) ENNReal.toReal_nonneg

/-- At full coverage (`s = 1` with `σ ≤ 1`), a deterministic 1-point `PMF.pure vStar` supported
inside `pV.support` preserves full coverage without increasing `H`-expectation. -/
theorem one_point_coverage_entropy {V : Type*} [Fintype V]
    (pV : PMF V) (σ H : V → ℝ) (hσ : ∀ v, σ v ≤ 1)
    (hs : 1 ≤ ∑ v : V, (pV v).toReal * σ v) :
    ∃ vStar ∈ pV.support,
      (Finset.univ.filter fun v ↦ (PMF.pure vStar) v ≠ 0).card = 1 ∧
      (1 : ℝ) ≤ ∑ v : V, (PMF.pure vStar v).toReal * σ v ∧
      ∑ v : V, (PMF.pure vStar v).toReal * H v ≤ ∑ v : V, (pV v).toReal * H v := by
  classical
  obtain ⟨vStar, hvStar, hH⟩ := exists_mem_support_le_expectation pV H
  have hsum_eq1 : ∑ v : V, (pV v).toReal * σ v = 1 :=
    le_antisymm (pV.sum_toReal_mul_le univ zero_le_one fun v _ ↦ hσ v) hs
  have hσv : σ vStar = 1 :=
    pmf_sum_mul_eq_one_imp hσ hsum_eq1 ((pV.mem_support_iff vStar).mp hvStar)
  have hfil : Finset.univ.filter (fun v ↦ (PMF.pure vStar) v ≠ 0) = {vStar} := by
    ext v; simp [PMF.pure_apply, eq_comm]
  have hpure_sum (F : V → ℝ) : ∑ v : V, (PMF.pure vStar v).toReal * F v = F vStar := by
    rw [sum_eq_single vStar (fun v _ hne ↦ by simp [PMF.pure_apply, hne])
      (fun hm ↦ (hm (mem_univ vStar)).elim)]
    simp [PMF.pure_apply]
  refine ⟨vStar, hvStar, by rw [hfil, card_singleton], ?_, ?_⟩
  · rw [hpure_sum, hσv]
  · rw [hpure_sum]; exact hH

private lemma two_point_reduction_aux {V : Type*} [Fintype V] (σ H : V → ℝ) :
    ∀ (k : ℕ) (p : PMF V),
      (Finset.univ.filter fun v ↦ p v ≠ 0).card ≤ k →
      ∃ p' : PMF V, (Finset.univ.filter fun v ↦ p' v ≠ 0).card ≤ 2 ∧
        ∑ v : V, (p v).toReal * σ v ≤ ∑ v : V, (p' v).toReal * σ v ∧
        ∑ v : V, (p' v).toReal * H v ≤ ∑ v : V, (p v).toReal * H v := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p hk
    let S : Finset V := Finset.univ.filter fun v ↦ p v ≠ 0
    by_cases hle2 : S.card ≤ 2
    · exact ⟨p, hle2, le_rfl, le_rfl⟩
    · have hgt2 : 2 < S.card := Nat.lt_of_not_ge hle2
      obtain ⟨v₁, hv₁⟩ : S.Nonempty := card_pos.mp (by omega)
      have hcard1 : 1 < (S.erase v₁).card := by rw [card_erase_of_mem hv₁]; omega
      obtain ⟨v₂, hv₂', v₃, hv₃', h23⟩ := Finset.one_lt_card.mp hcard1
      obtain ⟨h21, hv₂⟩ := mem_erase.mp hv₂'
      obtain ⟨h31, hv₃⟩ := mem_erase.mp hv₃'
      have h12 : v₁ ≠ v₂ := h21.symm
      have h13 : v₁ ≠ v₃ := h31.symm
      let a₁ : ℝ := σ v₂ - σ v₃
      let a₂ : ℝ := σ v₃ - σ v₁
      let a₃ : ℝ := σ v₁ - σ v₂
      let b₁ : ℝ := if a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 then 1 else a₁
      let b₂ : ℝ := if a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 then -1 else a₂
      let b₃ : ℝ := if a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 then 0 else a₃
      have hb_sum : b₁ + b₂ + b₃ = 0 := by
        dsimp [b₁, b₂, b₃]; split_ifs <;> ring
      have hb_cov : b₁ * σ v₁ + b₂ * σ v₂ + b₃ * σ v₃ = 0 := by
        dsimp [b₁, b₂, b₃]; split_ifs with ha
        · have hσ12 : σ v₁ = σ v₂ := by linarith [ha.2.2]
          linarith
        · dsimp [a₁, a₂, a₃]; ring
      have hb_ne : b₁ ≠ 0 ∨ b₂ ≠ 0 ∨ b₃ ≠ 0 := by
        dsimp [b₁, b₂, b₃]; split_ifs with ha
        · exact Or.inl one_ne_zero
        · by_contra h0
          push Not at h0
          exact ha ⟨h0.1, h0.2.1, h0.2.2⟩
      let sgn : ℝ := if b₁ * H v₁ + b₂ * H v₂ + b₃ * H v₃ ≤ 0 then 1 else -1
      have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
      let δ₁ : ℝ := sgn * b₁
      let δ₂ : ℝ := sgn * b₂
      let δ₃ : ℝ := sgn * b₃
      have hδ_sum : δ₁ + δ₂ + δ₃ = 0 := by
        dsimp [δ₁, δ₂, δ₃]; rw [← mul_add, ← mul_add, hb_sum, mul_zero]
      have hδ_cov : δ₁ * σ v₁ + δ₂ * σ v₂ + δ₃ * σ v₃ = 0 := by
        dsimp [δ₁, δ₂, δ₃]; linear_combination sgn * hb_cov
      have hδ_H : δ₁ * H v₁ + δ₂ * H v₂ + δ₃ * H v₃ ≤ 0 := by
        dsimp [δ₁, δ₂, δ₃, sgn]; split_ifs with hh <;> linarith
      have hδ_neg : δ₁ < 0 ∨ δ₂ < 0 ∨ δ₃ < 0 := by
        by_contra hnn
        push Not at hnn
        have h1 : δ₁ = 0 := by linarith
        have h2 : δ₂ = 0 := by linarith
        have h3 : δ₃ = 0 := by linarith
        rcases hb_ne with h | h | h
        · exact h ((mul_eq_zero.mp h1).resolve_left hsgn_ne)
        · exact h ((mul_eq_zero.mp h2).resolve_left hsgn_ne)
        · exact h ((mul_eq_zero.mp h3).resolve_left hsgn_ne)
      let δ : V → ℝ := fun v ↦
        if v = v₁ then δ₁ else if v = v₂ then δ₂ else if v = v₃ then δ₃ else 0
      have hδv₁ : δ v₁ = δ₁ := by simp [δ]
      have hδv₂ : δ v₂ = δ₂ := by simp [δ, h21]
      have hδv₃ : δ v₃ = δ₃ := by simp [δ, h31, h23.symm]
      let T : Finset V := {v₁, v₂, v₃}
      have hTS : T ⊆ S := by
        intro v hv
        simp only [T, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      let N : Finset V := T.filter fun v ↦ δ v < 0
      have hNne : N.Nonempty := by
        rcases hδ_neg with h | h | h
        · exact ⟨v₁, mem_filter.mpr ⟨by simp [T], by rwa [hδv₁]⟩⟩
        · exact ⟨v₂, mem_filter.mpr ⟨by simp [T], by rwa [hδv₂]⟩⟩
        · exact ⟨v₃, mem_filter.mpr ⟨by simp [T], by rwa [hδv₃]⟩⟩
      let t : ℝ := N.inf' hNne fun v ↦ (p v).toReal / (-δ v)
      obtain ⟨v₀, hv₀N, hv₀_eq⟩ := exists_mem_eq_inf' hNne fun v ↦ (p v).toReal / (-δ v)
      have ht_pos : 0 < t := by
        dsimp [t]; rw [hv₀_eq]
        have hv₀T := (mem_filter.mp hv₀N).1
        have hp₀ := toReal_pos_of_ne_zero (mem_filter.mp (hTS hv₀T)).2
        have hδ₀ : 0 < -δ v₀ := neg_pos.mpr (mem_filter.mp hv₀N).2
        exact div_pos hp₀ hδ₀
      let w : V → ℝ := fun v ↦ (p v).toReal + t * δ v
      have hw_nn (v : V) : 0 ≤ w v := by
        by_cases hvN : v ∈ N
        · have hle : t ≤ (p v).toReal / (-δ v) :=
            inf'_le (fun v' ↦ (p v').toReal / (-δ v')) hvN
          have hδv : 0 < -δ v := neg_pos.mpr (mem_filter.mp hvN).2
          have hmul := (le_div_iff₀ hδv).mp hle
          dsimp [w]; linarith
        · by_cases hvT : v ∈ T
          · have hδv : 0 ≤ δ v := by
              by_contra hlt
              exact hvN (mem_filter.mpr ⟨hvT, not_le.mp hlt⟩)
            dsimp [w]
            exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg ht_pos.le hδv)
          · have hv_off : δ v = 0 := by
              simp only [T, mem_insert, mem_singleton, not_or] at hvT
              simp [δ, hvT.1, hvT.2.1, hvT.2.2]
            dsimp [w]; rw [hv_off, mul_zero, add_zero]; exact ENNReal.toReal_nonneg
      have hsum_T (F : V → ℝ) :
          ∑ v : V, δ v * F v = δ₁ * F v₁ + δ₂ * F v₂ + δ₃ * F v₃ := by
        rw [← sum_subset (subset_univ T) fun v _ hvT ↦ by
          simp only [T, mem_insert, mem_singleton, not_or] at hvT
          simp [δ, hvT.1, hvT.2.1, hvT.2.2]]
        rw [sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton]
        rw [hδv₁, hδv₂, hδv₃]; ring
      have hsum_δ : ∑ v : V, δ v = 0 := by
        simpa using (hsum_T fun _ ↦ 1).trans (by linarith [hδ_sum])
      have hsum_w : ∑ v : V, w v = 1 := by
        simp_rw [w, sum_add_distrib, ← mul_sum, p.sum_toReal_eq_one, hsum_δ, mul_zero, add_zero]
      let p₁ : PMF V := PMF.ofFintype (fun v ↦ ENNReal.ofReal (w v)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hw_nn v, hsum_w, ENNReal.ofReal_one])
      have hp₁_toReal (v : V) : (p₁ v).toReal = w v := by
        rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn v)]
      let S₁ : Finset V := Finset.univ.filter fun v ↦ p₁ v ≠ 0
      have hS₁_sub : S₁ ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
        · by_contra hvS
          have hnv : p v = 0 := by simpa [S] using hvS
          have hp0 : (p v).toReal = 0 := by simp [hnv]
          have hvT : v ∉ T := fun h ↦ hvS (hTS h)
          simp only [T, mem_insert, mem_singleton, not_or] at hvT
          have hw0 : w v = 0 := by simp [w, hp0, δ, hvT.1, hvT.2.1, hvT.2.2]
          have hp₁0 : p₁ v = 0 := by simp [p₁, hw0]
          exact (mem_filter.mp hv).2 hp₁0
        · have hv₀S : v₀ ∈ S := hTS (mem_filter.mp hv₀N).1
          rw [← heq] at hv₀S
          have hδ₀ : δ v₀ ≠ 0 := (mem_filter.mp hv₀N).2.ne
          have hw₀ : w v₀ = 0 := by
            have ht_eq : t = (p v₀).toReal / (-δ v₀) := hv₀_eq
            dsimp [w]; rw [ht_eq]; field_simp [hδ₀]; ring
          have hp₁0 : p₁ v₀ = 0 := by simp [p₁, hw₀]
          exact (mem_filter.mp hv₀S).2 hp₁0
      have hS₁_lt : S₁.card < k := (card_lt_card hS₁_sub).trans_le hk
      obtain ⟨p', hp'_card, hp'_cov, hp'_H⟩ := ih S₁.card hS₁_lt p₁ le_rfl
      have hcov_eq : ∑ v : V, (p v).toReal * σ v = ∑ v : V, (p₁ v).toReal * σ v := by
        simp_rw [hp₁_toReal, w, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
        rw [hsum_T σ, hδ_cov, mul_zero, add_zero]
      have hH_le : ∑ v : V, (p₁ v).toReal * H v ≤ ∑ v : V, (p v).toReal * H v := by
        simp_rw [hp₁_toReal, w, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
        rw [hsum_T H]
        linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le hδ_H]
      exact ⟨p', hp'_card, hcov_eq ▸ hp'_cov, hp'_H.trans hH_le⟩

/-- **Two-point LP support reduction**: for any finite `V`, `pV : PMF V`, and functions
`σ H : V → ℝ` with `s ≤ ∑ v, (pV v).toReal * σ v`, there exists `p : PMF V` supported on at most
`2` elements preserving `s ≤ ∑ v, (p v).toReal * σ v` and `∑ v, (p v).toReal * H v ≤
∑ v, (pV v).toReal * H v`. -/
theorem two_point_coverage_entropy {V : Type*} [Fintype V]
    (pV : PMF V) (σ H : V → ℝ) {s : ℝ} (hs : s ≤ ∑ v : V, (pV v).toReal * σ v) :
    ∃ p : PMF V, (Finset.univ.filter fun v ↦ p v ≠ 0).card ≤ 2 ∧
      s ≤ ∑ v : V, (p v).toReal * σ v ∧
      ∑ v : V, (p v).toReal * H v ≤ ∑ v : V, (pV v).toReal * H v := by
  classical
  obtain ⟨p, hp_card, hp_cov, hp_H⟩ :=
    two_point_reduction_aux σ H (Finset.univ.filter fun v ↦ pV v ≠ 0).card pV le_rfl
  exact ⟨p, hp_card, hs.trans hp_cov, hp_H⟩

end TwoPointReduction

/-! ### Bounded-Length Prefix-Free Binary Codes via Dead-Branch Stripping -/

section BoundedPrefixFreeCode

private lemma take_succ_eq_append {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]'hi] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl

private lemma not_prefix_take_of_not_prefix {X : Type*} (c : X → List Bool)
    (hc : IsPrefixFreeCode c) {x₀ : X} {i : ℕ} (hi : i < (c x₀).length)
    (hno : ∀ y : X, ¬ ((c x₀).take i ++ [!((c x₀)[i]'hi)] <+: c y))
    {y : X} (hy : ¬ ((c x₀).take i ++ [(c x₀)[i]'hi] <+: c y)) :
    ¬ ((c x₀).take i <+: c y) := by
  intro hu
  let u := (c x₀).take i
  have hu_len : u.length = i := List.length_take_of_le hi.le
  rcases Nat.lt_or_ge i (c y).length with hiy | hiy
  · have htake : u ++ [(c y)[i]'hiy] <+: c y := by
      have h1 : (c y).take (i + 1) = (c y).take i ++ [(c y)[i]'hiy] :=
        take_succ_eq_append (c y) hiy
      have h2 : (c y).take i = u := by
        obtain ⟨r, hr⟩ := hu
        have hu' : u ++ r = c y := hr
        rw [← hu', ← hu_len, List.take_left]
      rw [← h2, ← h1]
      exact List.take_prefix (i + 1) (c y)
    cases hbit : (c y)[i]'hiy
    · by_cases hbi : (c x₀)[i]'hi = true
      · rw [hbi] at hno; exact hno y (by simpa [u, hbit] using htake)
      · have hbf : (c x₀)[i]'hi = false := Bool.eq_false_iff.mpr hbi
        exact hy (by simpa [u, hbit, hbf] using htake)
    · by_cases hbi : (c x₀)[i]'hi = true
      · exact hy (by simpa [u, hbit, hbi] using htake)
      · have hbf : (c x₀)[i]'hi = false := Bool.eq_false_iff.mpr hbi
        rw [hbf] at hno; exact hno y (by simpa [u, hbit] using htake)
  · have hcy_eq : c y = u := by
      have hlen_le : (c y).length ≤ u.length := by rw [hu_len]; exact hiy
      exact (hu.eq_of_length (le_antisymm hu.length_le hlen_le)).symm
    have hcx₀ : c y <+: c x₀ := by rw [hcy_eq]; exact List.take_prefix i (c x₀)
    have hyx : y = x₀ := isPrefixFreeCode_iff_forall_prefix.mp hc y x₀ hcx₀
    rw [hyx] at hy
    have hpref : u ++ [(c x₀)[i]'hi] <+: c x₀ := by
      dsimp [u]; rw [← take_succ_eq_append (c x₀) hi]
      exact List.take_prefix (i + 1) (c x₀)
    exact hy hpref

private lemma prefixFreeCode_compress {X : Type*} [Fintype X] :
    ∀ (N : ℕ) (c : X → List Bool),
      IsPrefixFreeCode c →
      (∑ x : X, (c x).length) ≤ N →
      ∃ c' : X → List Bool, IsPrefixFreeCode c' ∧
        (∀ x : X, (c' x).length ≤ (c x).length) ∧
        ∀ x : X, (c' x).length ≤ Fintype.card X - 1 := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro c hc hN
    by_cases hred : ∃ (x₀ : X) (i : ℕ) (hi : i < (c x₀).length),
        ∀ y : X, ¬ ((c x₀).take i ++ [!((c x₀)[i]'hi)] <+: c y)
    · obtain ⟨x₀, i, hi, hno⟩ := hred
      let u := (c x₀).take i
      let b := (c x₀)[i]'hi
      have hu_len : u.length = i := List.length_take_of_le hi.le
      have hub_x₀ : u ++ [b] <+: c x₀ := by
        dsimp [u, b]; rw [← take_succ_eq_append (c x₀) hi]
        exact List.take_prefix (i + 1) (c x₀)
      let c' : X → List Bool := fun y ↦
        if u ++ [b] <+: c y then u ++ (c y).drop (i + 1) else c y
      have hdecomp (y : X) (hy : u ++ [b] <+: c y) :
          c y = u ++ b :: (c y).drop (i + 1) ∧ c' y = u ++ (c y).drop (i + 1) := by
        obtain ⟨r, hr⟩ := hy
        have hdrop : (c y).drop (i + 1) = r := by
          have hlen : (u ++ [b]).length = i + 1 := by simp [hu_len]
          rw [← hr, ← hlen]; exact List.drop_left
        have hy' : u ++ [b] <+: c y := ⟨r, hr⟩
        refine ⟨?_, ?_⟩
        · rw [hdrop, ← hr, List.append_assoc]; rfl
        · simp [c', hy']
      have hlen_le (y : X) : (c' y).length ≤ (c y).length := by
        by_cases hy : u ++ [b] <+: c y
        · obtain ⟨_, hc'y⟩ := hdecomp y hy
          rw [hc'y, List.length_append, List.length_drop, hu_len]
          have hle : i + 1 ≤ (c y).length := by simpa [hu_len] using hy.length_le
          omega
        · simp [c', hy]
      have hlen_lt_x₀ : (c' x₀).length < (c x₀).length := by
        obtain ⟨_, hc'x₀⟩ := hdecomp x₀ hub_x₀
        rw [hc'x₀, List.length_append, List.length_drop, hu_len]
        omega
      have hsum_lt : ∑ y : X, (c' y).length < ∑ y : X, (c y).length :=
        sum_lt_sum (fun y _ ↦ hlen_le y) ⟨x₀, mem_univ x₀, hlen_lt_x₀⟩
      have hpf' : IsPrefixFreeCode c' := isPrefixFreeCode_iff_forall_prefix.mpr fun y₁ y₂ hp ↦ by
        by_cases hy₁ : u ++ [b] <+: c y₁ <;> by_cases hy₂ : u ++ [b] <+: c y₂
        · obtain ⟨hcy₁, hc'y₁⟩ := hdecomp y₁ hy₁
          obtain ⟨hcy₂, hc'y₂⟩ := hdecomp y₂ hy₂
          rw [hc'y₁, hc'y₂, List.prefix_append_right_inj] at hp
          have hcy_pre : c y₁ <+: c y₂ := by
            rw [hcy₁, hcy₂, List.prefix_append_right_inj, List.cons_prefix_cons]
            exact ⟨rfl, hp⟩
          exact isPrefixFreeCode_iff_forall_prefix.mp hc y₁ y₂ hcy_pre
        · obtain ⟨_, hc'y₁⟩ := hdecomp y₁ hy₁
          have hc'y₂ : c' y₂ = c y₂ := by simp [c', hy₂]
          rw [hc'y₁, hc'y₂] at hp
          have hu_pre : u <+: c y₂ := (List.prefix_append u _).trans hp
          exact absurd hu_pre (not_prefix_take_of_not_prefix c hc hi hno hy₂)
        · obtain ⟨_, hc'y₂⟩ := hdecomp y₂ hy₂
          have hc'y₁ : c' y₁ = c y₁ := by simp [c', hy₁]
          rw [hc'y₁, hc'y₂] at hp
          have hu_sub : c y₁ <+: u ∨ u <+: c y₁ := by
            obtain ⟨t, ht⟩ := hp
            rcases List.append_eq_append_iff.mp ht with ⟨a', ha', _⟩ | ⟨a', ha', _⟩
            · exact Or.inl ⟨a', ha'.symm⟩
            · exact Or.inr ⟨a', ha'.symm⟩
          rcases hu_sub with hpre_u | hu_pre
          · have hcy_pre : c y₁ <+: c y₂ := hpre_u.trans ((List.prefix_append u [b]).trans hy₂)
            exact isPrefixFreeCode_iff_forall_prefix.mp hc y₁ y₂ hcy_pre
          · exact absurd hu_pre (not_prefix_take_of_not_prefix c hc hi hno hy₁)
        · have hc'y₁ : c' y₁ = c y₁ := by simp [c', hy₁]
          have hc'y₂ : c' y₂ = c y₂ := by simp [c', hy₂]
          rw [hc'y₁, hc'y₂] at hp
          exact isPrefixFreeCode_iff_forall_prefix.mp hc y₁ y₂ hp
      obtain ⟨c'', hpf'', hlen_le'', hlen_card''⟩ :=
        ih (∑ y : X, (c' y).length) (hsum_lt.trans_le hN) c' hpf' le_rfl
      exact ⟨c'', hpf'', fun y ↦ (hlen_le'' y).trans (hlen_le y), hlen_card''⟩
    · push Not at hred
      refine ⟨c, hc, fun _ ↦ le_rfl, fun x ↦ ?_⟩
      let m := (c x).length
      have hmem (i : Fin m) : ∃ y : X, (c x).take i.1 ++ [!((c x)[i.1]'i.isLt)] <+: c y :=
        hred x i.1 i.isLt
      let f : Fin m → X := fun i ↦ Classical.choose (hmem i)
      have hf_pre (i : Fin m) : (c x).take i.1 ++ [!((c x)[i.1]'i.isLt)] <+: c (f i) :=
        Classical.choose_spec (hmem i)
      have hf_ne_x (i : Fin m) : f i ≠ x := fun hfx ↦ by
        have hp := hf_pre i
        rw [hfx] at hp
        have hi_lt : i.1 < ((c x).take i.1 ++ [!((c x)[i.1]'i.isLt)]).length := by
          simp [List.length_take_of_le i.isLt.le]
        have hget := hp.getElem hi_lt
        have hlhs : ((c x).take i.1 ++ [!((c x)[i.1]'i.isLt)])[i.1]'hi_lt =
            !((c x)[i.1]'i.isLt) := by
          simp [List.getElem_append_right, List.length_take_of_le i.isLt.le]
        rw [hlhs] at hget
        exact Bool.not_ne_self _ hget
      have hf_lt {i j : Fin m} (hij : i.1 < j.1) : f i ≠ f j := fun hfeq ↦ by
        have hpi := hf_pre i
        have hpj := hf_pre j
        have hi_lt : i.1 < ((c x).take i.1 ++ [!((c x)[i.1]'i.isLt)]).length := by
          simp [List.length_take_of_le i.isLt.le]
        have hj_lt : i.1 < ((c x).take j.1 ++ [!((c x)[j.1]'j.isLt)]).length := by
          simp [List.length_take_of_le j.isLt.le]; omega
        have hget1 := hpi.getElem hi_lt
        have hget2 := hpj.getElem hj_lt
        have hlhs1 : ((c x).take i.1 ++ [!((c x)[i.1]'i.isLt)])[i.1]'hi_lt =
            !((c x)[i.1]'i.isLt) := by
          simp [List.getElem_append_right, List.length_take_of_le i.isLt.le]
        have hlhs2 : ((c x).take j.1 ++ [!((c x)[j.1]'j.isLt)])[i.1]'hj_lt =
            (c x)[i.1]'i.isLt := by
          rw [List.getElem_append_left (by simp [List.length_take_of_le j.isLt.le]; omega)]
          simp
        have h1 : (c (f i))[i.1]? = some (!((c x)[i.1]'i.isLt)) := by
          rw [List.getElem?_eq_getElem (lt_of_lt_of_le hi_lt hpi.length_le), ← hget1, hlhs1]
        have h2 : (c (f j))[i.1]? = some ((c x)[i.1]'i.isLt) := by
          rw [List.getElem?_eq_getElem (lt_of_lt_of_le hj_lt hpj.length_le), ← hget2, hlhs2]
        rw [hfeq, h2] at h1
        exact Bool.not_ne_self _ (Option.some.inj h1).symm
      let g : Option (Fin m) → X
        | none => x
        | some i => f i
      have hg_inj : Function.Injective g := by
        rintro (i | i) (j | j) h
        · rfl
        · exact absurd h.symm (hf_ne_x j)
        · exact absurd h (hf_ne_x i)
        · congr 1
          rcases lt_trichotomy i.1 j.1 with hij | hij | hij
          · exact absurd h (hf_lt hij)
          · exact Fin.ext hij
          · exact absurd h.symm (hf_lt hij)
      have hcard := Fintype.card_le_of_injective g hg_inj
      simp only [Fintype.card_option, Fintype.card_fin] at hcard
      dsimp [m] at hcard
      omega

/-- **Bounded-length binary prefix-free source coding**: for any finite `X` and
full-support `p : PMF X`, there exists an injective binary prefix-free code `c : X → List Bool`
whose maximum codeword length is at most `Fintype.card X - 1` and whose expected length satisfies
`expectedCodeLength p (fun x ↦ (c x).length) < pmfEntropyBase 2 p + 1`. -/
theorem exists_bounded_prefixFreeCode {X : Type*} [Fintype X]
    (p : PMF X) (hp : ∀ x : X, p x ≠ 0) :
    ∃ c : X → List Bool, IsPrefixFreeCode c ∧
      (∀ x : X, (c x).length ≤ Fintype.card X - 1) ∧
      expectedCodeLength p (fun x ↦ (c x).length) < pmfEntropyBase 2 p + 1 := by
  obtain ⟨c₀, hpf₀, _, _, hlt₀⟩ :=
    exists_isPrefixFreeCode_shannon_bounds (A := Bool) (by decide : 2 ≤ Fintype.card Bool) hp
  rw [Fintype.card_bool] at hlt₀
  obtain ⟨c, hpf, hlen_le, hlen_card⟩ :=
    prefixFreeCode_compress (∑ x : X, (c₀ x).length) c₀ hpf₀ le_rfl
  refine ⟨c, hpf, hlen_card, lt_of_le_of_lt ?_ hlt₀⟩
  rw [expectedCodeLength_def, expectedCodeLength_def]
  exact sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hlen_le x)) ENNReal.toReal_nonneg

/-- Support-restricted bounded-length binary prefix-free code on `p.support` for arbitrary
`p : PMF X`. -/
theorem exists_bounded_prefixFreeCode_restrictSupport {X : Type*} [Fintype X]
    (p : PMF X) [Fintype p.support] :
    ∃ c : p.support → List Bool, IsPrefixFreeCode c ∧
      (∀ x : p.support, (c x).length ≤ Fintype.card p.support - 1) ∧
      expectedCodeLength p.restrictSupport (fun x ↦ (c x).length) < pmfEntropyBase 2 p + 1 := by
  obtain ⟨c, hpf, hcard, hlt⟩ :=
    exists_bounded_prefixFreeCode p.restrictSupport p.restrictSupport_apply_ne_zero
  rw [pmfEntropyBase_restrictSupport] at hlt
  exact ⟨c, hpf, hcard, hlt⟩

private lemma exists_bounded_prefixFreeCode_map {Θ L : Type*} [Fintype Θ] [Fintype L]
    (q : PMF Θ) (h : Θ → L) :
    ∃ (Img : Finset L) (c : L → List Bool),
      (∀ θ ∈ q.support, h θ ∈ Img) ∧
      (∀ ℓ₁ ∈ Img, ∀ ℓ₂ ∈ Img, c ℓ₁ <+: c ℓ₂ → ℓ₁ = ℓ₂) ∧
      (∀ ℓ : L, (c ℓ).length ≤ Fintype.card Θ - 1) ∧
      ∑ θ : Θ, (q θ).toReal * ((c (h θ)).length : ℝ) < pmfEntropyBase 2 (q.map h) + 1 := by
  classical
  let p := q.map h
  let Img : Finset L := Finset.univ.filter fun ℓ ↦ p ℓ ≠ 0
  obtain ⟨c₀, hpf₀, hcard₀, hlt₀⟩ := exists_bounded_prefixFreeCode_restrictSupport p
  let c : L → List Bool := fun ℓ ↦ if hℓ : ℓ ∈ p.support then c₀ ⟨ℓ, hℓ⟩ else []
  have hImg_sub : Img ⊆ Finset.univ.image h := by
    intro ℓ hℓ
    have hp_pos : 0 < (p ℓ).toReal := toReal_pos_of_ne_zero (mem_filter.mp hℓ).2
    rw [pmf_map_toReal_eq] at hp_pos
    by_contra hnot
    have hempty : Finset.univ.filter (h · = ℓ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun θ _ heq ↦ hnot (mem_image.mpr ⟨θ, mem_univ θ, heq⟩)
    simp [hempty] at hp_pos
  have hImg_card : Fintype.card p.support ≤ Fintype.card Θ := by
    let e : p.support ≃ Img :=
      { toFun := fun x ↦ ⟨x.1, mem_filter.mpr ⟨mem_univ _, (p.mem_support_iff x.1).mp x.2⟩⟩
        invFun := fun x ↦ ⟨x.1, (p.mem_support_iff x.1).mpr (mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
    exact (card_le_card hImg_sub).trans (card_image_le.trans (by simp))
  have hmem_Img (θ : Θ) (hθ : θ ∈ q.support) : h θ ∈ Img := by
    refine mem_filter.mpr ⟨mem_univ _, fun h0 ↦ ?_⟩
    have hq_pos : 0 < (q θ).toReal := toReal_pos_of_ne_zero ((q.mem_support_iff θ).mp hθ)
    have hp_eq : (p (h θ)).toReal = 0 := by simp [h0]
    rw [pmf_map_toReal_eq] at hp_eq
    have hle : (q θ).toReal ≤ ∑ θ' ∈ Finset.univ.filter (h · = h θ), (q θ').toReal :=
      single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (mem_filter.mpr ⟨mem_univ θ, rfl⟩)
    linarith
  have hpf (ℓ₁ : L) (h₁ : ℓ₁ ∈ Img) (ℓ₂ : L) (h₂ : ℓ₂ ∈ Img) (hp : c ℓ₁ <+: c ℓ₂) :
      ℓ₁ = ℓ₂ := by
    have hs₁ : ℓ₁ ∈ p.support := (p.mem_support_iff ℓ₁).mpr (mem_filter.mp h₁).2
    have hs₂ : ℓ₂ ∈ p.support := (p.mem_support_iff ℓ₂).mpr (mem_filter.mp h₂).2
    simp only [c, hs₁, hs₂, ↓reduceDIte] at hp
    exact congrArg Subtype.val (isPrefixFreeCode_iff_forall_prefix.mp hpf₀ ⟨ℓ₁, hs₁⟩ ⟨ℓ₂, hs₂⟩ hp)
  have hlen (ℓ : L) : (c ℓ).length ≤ Fintype.card Θ - 1 := by
    dsimp [c]; split_ifs with hℓ
    · exact (hcard₀ ⟨ℓ, hℓ⟩).trans (Nat.sub_le_sub_right hImg_card 1)
    · exact Nat.zero_le _
  have hexp : ∑ θ : Θ, (q θ).toReal * ((c (h θ)).length : ℝ) =
      expectedCodeLength p.restrictSupport (fun x ↦ (c₀ x).length) := by
    let e : p.support ≃ Img :=
      { toFun := fun x ↦ ⟨x.1, mem_filter.mpr ⟨mem_univ _, (p.mem_support_iff x.1).mp x.2⟩⟩
        invFun := fun x ↦ ⟨x.1, (p.mem_support_iff x.1).mpr (mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [expectedCodeLength_def]
    calc ∑ θ : Θ, (q θ).toReal * ((c (h θ)).length : ℝ)
        = ∑ ℓ : L, ∑ θ ∈ Finset.univ.filter (h · = ℓ),
            (q θ).toReal * ((c (h θ)).length : ℝ) :=
          (sum_fiberwise univ h fun θ ↦ (q θ).toReal * ((c (h θ)).length : ℝ)).symm
      _ = ∑ ℓ : L, (p ℓ).toReal * ((c ℓ).length : ℝ) := by
          refine sum_congr rfl fun ℓ _ ↦ ?_
          rw [pmf_map_toReal_eq, sum_mul]
          refine sum_congr rfl fun θ hθ ↦ ?_
          rw [(mem_filter.mp hθ).2]
      _ = ∑ ℓ ∈ Img, (p ℓ).toReal * ((c ℓ).length : ℝ) :=
          (sum_subset (subset_univ Img) fun ℓ _ hℓ ↦ by
            have hp0 : p ℓ = 0 := by simpa [Img] using hℓ
            simp [hp0]).symm
      _ = ∑ x : Img, (p x.1).toReal * ((c x.1).length : ℝ) := (sum_coe_sort Img _).symm
      _ = ∑ x : p.support, (p.restrictSupport x).toReal * ((c₀ x).length : ℝ) := by
          rw [← e.sum_comp]
          refine sum_congr rfl fun x _ ↦ ?_
          have hx : x.1 ∈ p.support := x.2
          dsimp [e, c]
          rw [dite_eq_left hx]
  exact ⟨Img, c, hmem_Img, hpf, hlen, hexp ▸ hlt₀⟩

end BoundedPrefixFreeCode

/-! ### Prefix-Free List-Code Reader and Proposition 5 Upper Bound -/

section Prop5Upper

private def readListCode {Θ Y J : Type*} [Fintype Y] {n : ℕ}
    (Img : Finset (ListCand Y n)) (c : ListCand Y n → List Bool)
    (src : J → Θ → Bool) (reqOf : ℕ → J) (d : Y) :
    ℕ → List Bool → FixedProto Θ Y J Bool
  | 0, u =>
      if h : ∃ ℓ ∈ Img, c ℓ = u then
        fixedListProto d (Classical.choose h).val.toList
      else .stop d
  | k + 1, u =>
      if h : ∃ ℓ ∈ Img, c ℓ = u then
        fixedListProto d (Classical.choose h).val.toList
      else
        .call (reqOf u.length) (fun θ ↦ PMF.pure (src (reqOf u.length) θ)) fun b ↦
          readListCode Img c src reqOf d k (u ++ [b])

private lemma readListCode_props {Θ Y J : Type*} [Fintype Y] {n : ℕ}
    (Img : Finset (ListCand Y n)) (c : ListCand Y n → List Bool)
    (src : J → Θ → Bool) (reqOf : ℕ → J) (d : Y) :
    ∀ (k : ℕ) (u : List Bool) (tr : List (J × Bool)),
      (readListCode Img c src reqOf d k u).RespectsBank (detSourceBank src) tr ∧
      (readListCode Img c src reqOf d k u).toProto.IsSourceFirst ∧
      (readListCode Img c src reqOf d k u).toProto.NoRand ∧
      (readListCode Img c src reqOf d k u).toProto.vdepth ≤ n ∧
      (readListCode Img c src reqOf d k u).toProto.qdepth ≤ k := by
  have hleaf (k : ℕ) (u : List Bool) (tr : List (J × Bool)) (L : ListCand Y n) :
      (fixedListProto (Θ := Θ) (J := J) (Z := Bool) d L.val.toList).RespectsBank
        (detSourceBank src) tr ∧
      (fixedListProto (Θ := Θ) (J := J) (Z := Bool) d L.val.toList).toProto.IsSourceFirst ∧
      (fixedListProto (Θ := Θ) (J := J) (Z := Bool) d L.val.toList).toProto.NoRand ∧
      (fixedListProto (Θ := Θ) (J := J) (Z := Bool) d L.val.toList).toProto.vdepth ≤ n ∧
      (fixedListProto (Θ := Θ) (J := J) (Z := Bool) d L.val.toList).toProto.qdepth ≤ k := by
    refine ⟨fixedListProto_respectsBank _ d _ tr, ?_, ?_, ?_, ?_⟩ <;> rw [fixedListProto_toProto]
    · exact isTargetOnly_isSourceFirst (listProto_isTargetOnly d _)
    · exact listProto_noRand d _
    · have h1 := listProto_vdepth_le (Θ := Θ) (Z := Bool) d L.val.toList
      rw [length_toList] at h1
      have hcard := L.card_le
      omega
    · rw [listProto_qdepth]; exact Nat.zero_le _
  intro k
  induction k with
  | zero =>
      intro u tr
      dsimp only [readListCode]
      split_ifs with h
      · exact hleaf 0 u tr (Classical.choose h)
      · refine ⟨trivial, trivial, Proto.noRand_stop d, Nat.zero_le _, Nat.zero_le _⟩
  | succ k ih =>
      intro u tr
      dsimp only [readListCode]
      split_ifs with h
      · exact hleaf (k + 1) u tr (Classical.choose h)
      · have ih' (b : Bool) := ih (u ++ [b]) (tr ++ [(reqOf u.length, b)])
        refine ⟨⟨trivial, rfl, fun b ↦ (ih' b).1⟩, fun b ↦ (ih' b).2.1,
          (Proto.noRand_call _ _).mpr fun b ↦ (ih' b).2.2.1,
          by rw [FixedProto.toProto_call, Proto.vdepth_call]
             exact Finset.sup_le fun b _ ↦ (ih' b).2.2.2.1,
          by rw [FixedProto.toProto_call, Proto.qdepth_call]
             have hsup := Finset.sup_le fun b (_ : b ∈ univ) ↦ (ih' b).2.2.2.2
             omega⟩

private lemma readListCode_spec {Θ Y J : Type*} [Fintype Y] {n : ℕ}
    (Img : Finset (ListCand Y n)) (c : ListCand Y n → List Bool)
    (src : J → Θ → Bool) (reqOf : ℕ → J) (d : Y) (f : Θ → Y → Bool)
    (hpf : ∀ ℓ₁ ∈ Img, ∀ ℓ₂ ∈ Img, c ℓ₁ <+: c ℓ₂ → ℓ₁ = ℓ₂)
    {ℓ : ListCand Y n} (hℓ : ℓ ∈ Img) {θ : Θ}
    (hsrc : ∀ j : ℕ, src (reqOf j) θ = (c ℓ).getD j false) :
    ∀ (k : ℕ) (u : List Bool), u <+: c ℓ → (c ℓ).length ≤ u.length + k →
      cov f θ ℓ.val ≤ (readListCode Img c src reqOf d k u).toProto.acc f exactVerifier θ ∧
        (readListCode Img c src reqOf d k u).toProto.ecalls f exactVerifier θ + u.length =
          (c ℓ).length := by
  have hleaf (u : List Bool) (h : ∃ ℓ' ∈ Img, c ℓ' = u) (hu : u <+: c ℓ) :
      cov f θ ℓ.val ≤ (fixedListProto (Θ := Θ) (J := J) (Z := Bool) d
        (Classical.choose h).val.toList).toProto.acc f exactVerifier θ ∧
      (fixedListProto (Θ := Θ) (J := J) (Z := Bool) d
        (Classical.choose h).val.toList).toProto.ecalls f exactVerifier θ + u.length =
        (c ℓ).length := by
    obtain ⟨hℓ', hcℓ'⟩ := Classical.choose_spec h
    have heq : Classical.choose h = ℓ := hpf _ hℓ' ℓ hℓ (hcℓ'.symm ▸ hu)
    rw [heq, fixedListProto_toProto]
    refine ⟨?_, ?_⟩
    · exact (cov_le_listProto_succ d f ℓ.val n ℓ.card_le θ).trans
        (Proto.succ_le_acc f exactVerifier _ θ n)
    · rw [listProto_ecalls, zero_add, ← heq, hcℓ']
  intro k
  induction k with
  | zero =>
      intro u hu hlen
      dsimp only [readListCode]
      split_ifs with h
      · exact hleaf u h hu
      · exfalso
        have hu_eq : u = c ℓ := hu.eq_of_length (le_antisymm hu.length_le (by omega))
        exact h ⟨ℓ, hℓ, hu_eq.symm⟩
  | succ k ih =>
      intro u hu hlen
      dsimp only [readListCode]
      split_ifs with h
      · exact hleaf u h hu
      · have hne : c ℓ ≠ u := fun heq ↦ h ⟨ℓ, hℓ, heq⟩
        obtain ⟨r, hr⟩ := hu
        obtain ⟨b, r', rfl⟩ : ∃ b r', r = b :: r' := by
          cases r with
          | nil => exact absurd (by simpa using hr.symm) hne
          | cons b r' => exact ⟨b, r', rfl⟩
        have hbit : (c ℓ).getD u.length false = b := by
          rw [← hr]; simp [List.getD_eq_getElem?_getD]
        have hu' : u ++ [b] <+: c ℓ := ⟨r', by rw [← hr]; simp⟩
        have hlen' : (c ℓ).length ≤ (u ++ [b]).length + k := by simp; omega
        obtain ⟨ha, he⟩ := ih (u ++ [b]) hu' hlen'
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at he
        rw [FixedProto.toProto_call, Proto.acc_call, Proto.ecalls_call,
          Fintype.sum_bool, Fintype.sum_bool]
        have hsum_acc :
            (PMF.pure (src (reqOf u.length) θ) true).toReal *
                (readListCode Img c src reqOf d k (u ++ [true])).toProto.acc f exactVerifier θ +
              (PMF.pure (src (reqOf u.length) θ) false).toReal *
                (readListCode Img c src reqOf d k (u ++ [false])).toProto.acc f exactVerifier θ =
              (readListCode Img c src reqOf d k (u ++ [b])).toProto.acc f exactVerifier θ := by
          rw [hsrc u.length, hbit]; cases b <;> simp
        have hsum_ec :
            (PMF.pure (src (reqOf u.length) θ) true).toReal *
                (readListCode Img c src reqOf d k (u ++ [true])).toProto.ecalls
                  f exactVerifier θ +
              (PMF.pure (src (reqOf u.length) θ) false).toReal *
                (readListCode Img c src reqOf d k (u ++ [false])).toProto.ecalls
                  f exactVerifier θ =
              (readListCode Img c src reqOf d k (u ++ [b])).toProto.ecalls f exactVerifier θ := by
          rw [hsrc u.length, hbit]; cases b <;> simp
        rw [hsum_acc, hsum_ec]
        exact ⟨ha, by linarith⟩

private lemma pmf_sum_of_card_le_two {V : Type*} [Fintype V] (p : PMF V)
    (hp : (Finset.univ.filter fun v ↦ p v ≠ 0).card ≤ 2) :
    ∃ (v₀ v₁ : V) (r₀ r₁ : ℝ), 0 ≤ r₀ ∧ 0 ≤ r₁ ∧ r₀ + r₁ = 1 ∧
      ∀ φ : V → ℝ, ∑ v : V, (p v).toReal * φ v = r₀ * φ v₀ + r₁ * φ v₁ := by
  classical
  let S : Finset V := Finset.univ.filter fun v ↦ p v ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨v, hv⟩ := p.support_nonempty
    exact ⟨v, mem_filter.mpr ⟨mem_univ v, (p.mem_support_iff v).mp hv⟩⟩
  have hsum_S (φ : V → ℝ) : ∑ v : V, (p v).toReal * φ v = ∑ v ∈ S, (p v).toReal * φ v :=
    (sum_subset (subset_univ S) fun v _ hv ↦ by
      have hp0 : p v = 0 := by simpa [S] using hv
      simp [hp0]).symm
  have h1_S : ∑ v ∈ S, (p v).toReal = 1 := by
    have h := hsum_S fun _ ↦ 1
    simp only [mul_one, p.sum_toReal_eq_one] at h
    exact h.symm
  have hpS : S.card ≤ 2 := hp
  rcases (by have := hSne.card_pos; omega : S.card = 1 ∨ S.card = 2) with hcard1 | hcard2
  · obtain ⟨v₀, hS⟩ := Finset.card_eq_one.mp hcard1
    have hpv₀ : (p v₀).toReal = 1 := by simpa [hS] using h1_S
    refine ⟨v₀, v₀, 1, 0, zero_le_one, le_rfl, by norm_num, fun φ ↦ ?_⟩
    rw [hsum_S φ, hS, sum_singleton, hpv₀]; ring
  · obtain ⟨v₀, v₁, hne, hS⟩ := Finset.card_eq_two.mp hcard2
    refine ⟨v₀, v₁, (p v₀).toReal, (p v₁).toReal, ENNReal.toReal_nonneg,
      ENNReal.toReal_nonneg, ?_, fun φ ↦ ?_⟩
    · simpa [hS, sum_pair hne] using h1_S
    · rw [hsum_S φ, hS, sum_pair hne]

/-- **Proposition 5 upper bound (`prop:general`)**: for any finite nonempty `Θ`, `Y`, arbitrary
acceptance predicate `f : Θ → Y → Bool` with `∀ θ, ∃ y, f θ y = true`, prior `q : PMF Θ`, target
budget `n`, and target accuracy `s ∈ [0, 1]`, there exist deterministic request-indexed binary
sources `src : Fin 2 × ℕ → Θ → Bool` (depending only on `(θ, (v, j))`, sharing only the coin
choice `v ∈ Fin 2` in the request) and a source-first binary-reply protocol `t` obeying
`t.RespectsBank (detSourceBank src) []`, `t.toProto.IsSourceFirst`, `t.toProto.vdepth ≤ n`,
`t.toProto.qdepth ≤ Fintype.card Θ - 1`, `s ≤ t.toProto.pAcc f exactVerifier q`, and
`t.toProto.pEcalls f exactVerifier q ≤ Rn f n q s + Real.logb 2 (Rn f n q s + 1) + 5`. -/
theorem prop5_upper {Θ Y : Type*} [Fintype Θ] [Nonempty Θ] [Fintype Y] [Nonempty Y]
    (f : Θ → Y → Bool) (hacc : ∀ θ, ∃ y, f θ y = true) (q : PMF Θ) (n : ℕ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (src : Fin 2 × ℕ → Θ → Bool) (t : FixedProto Θ Y (Fin 2 × ℕ) Bool),
      t.RespectsBank (detSourceBank src) [] ∧
      t.toProto.IsSourceFirst ∧
      t.toProto.vdepth ≤ n ∧
      t.toProto.qdepth ≤ Fintype.card Θ - 1 ∧
      s ≤ t.toProto.pAcc f exactVerifier q ∧
      t.toProto.pEcalls f exactVerifier q ≤ Rn f n q s + Real.logb 2 (Rn f n q s + 1) + 5 := by
  classical
  obtain ⟨W, hW_cov, hW_I⟩ := Rn_attained f n q hacc hs.2
  obtain ⟨V, _, _, pV, g, _, hmap, hent⟩ := sfrl_finite q W
  let σ : V → ℝ := fun v ↦ ∑ θ : Θ, (q θ).toReal * cov f θ (g θ v).val
  let H : V → ℝ := fun v ↦ pmfEntropyBase 2 (q.map fun θ ↦ g θ v)
  have hσ_avg : ∑ v : V, (pV v).toReal * σ v = listCov f q W := by
    calc ∑ v : V, (pV v).toReal * σ v
        = ∑ θ : Θ, (q θ).toReal * ∑ v : V, (pV v).toReal * cov f θ (g θ v).val := by
          simp_rw [σ, mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun θ _ ↦ sum_congr rfl fun v _ ↦ by ring
      _ = ∑ θ : Θ, (q θ).toReal * ∑ L : ListCand Y n, (W θ L).toReal * cov f θ L.val := by
          refine sum_congr rfl fun θ _ ↦ congrArg ((q θ).toReal * ·) ?_
          rw [← sum_fiberwise univ (g θ) fun v ↦ (pV v).toReal * cov f θ (g θ v).val]
          refine sum_congr rfl fun L _ ↦ ?_
          rw [← hmap θ, pmf_map_toReal_eq, sum_mul]
          exact sum_congr rfl fun v hv ↦ by rw [(mem_filter.mp hv).2]
      _ = listCov f q W := by
          rw [listCov_def]; exact sum_congr rfl fun θ _ ↦ by
            rw [mul_sum]; exact sum_congr rfl fun L _ ↦ by ring
  obtain ⟨p₂, hp₂_card, hp₂_cov, hp₂_ent⟩ :=
    two_point_coverage_entropy pV σ H (hW_cov.trans_eq hσ_avg.symm)
  obtain ⟨v₀, v₁, r₀, r₁, hr₀, hr₁, hr_sum, hp₂_sum⟩ := pmf_sum_of_card_le_two p₂ hp₂_card
  let vOf : Fin 2 → V := ![v₀, v₁]
  have hcode (i : Fin 2) := exists_bounded_prefixFreeCode_map q (fun θ ↦ g θ (vOf i))
  let Img : Fin 2 → Finset (ListCand Y n) := fun i ↦ Classical.choose (hcode i)
  let c : Fin 2 → ListCand Y n → List Bool :=
    fun i ↦ Classical.choose (Classical.choose_spec (hcode i))
  have hImg_mem (i : Fin 2) (θ : Θ) (hθ : θ ∈ q.support) : g θ (vOf i) ∈ Img i :=
    (Classical.choose_spec (Classical.choose_spec (hcode i))).1 θ hθ
  have hpf (i : Fin 2) :
      ∀ ℓ₁ ∈ Img i, ∀ ℓ₂ ∈ Img i, c i ℓ₁ <+: c i ℓ₂ → ℓ₁ = ℓ₂ :=
    (Classical.choose_spec (Classical.choose_spec (hcode i))).2.1
  have hlen_bound (i : Fin 2) (ℓ : ListCand Y n) : (c i ℓ).length ≤ Fintype.card Θ - 1 :=
    (Classical.choose_spec (Classical.choose_spec (hcode i))).2.2.1 ℓ
  have hexp_lt (i : Fin 2) :
      ∑ θ : Θ, (q θ).toReal * ((c i (g θ (vOf i))).length : ℝ) < H (vOf i) + 1 :=
    (Classical.choose_spec (Classical.choose_spec (hcode i))).2.2.2
  let K : Fin 2 → ℕ := fun i ↦ (Img i).sup fun ℓ ↦ (c i ℓ).length
  have hK_le (i : Fin 2) : K i ≤ Fintype.card Θ - 1 :=
    Finset.sup_le fun ℓ _ ↦ hlen_bound i ℓ
  let src : Fin 2 × ℕ → Θ → Bool := fun p θ ↦ (c p.1 (g θ (vOf p.1))).getD p.2 false
  let d : Y := Classical.arbitrary Y
  let tSub : Fin 2 → FixedProto Θ Y (Fin 2 × ℕ) Bool :=
    fun i ↦ readListCode (Img i) (c i) src (fun j ↦ (i, j)) d (K i) []
  have hsub_props (i : Fin 2) :=
    readListCode_props (Img i) (c i) src (fun j ↦ (i, j)) d (K i) [] []
  have hsub_spec (i : Fin 2) {θ : Θ} (hθ : θ ∈ q.support) :
      cov f θ (g θ (vOf i)).val ≤ (tSub i).toProto.acc f exactVerifier θ ∧
        (tSub i).toProto.ecalls f exactVerifier θ = (c i (g θ (vOf i))).length := by
    have hsp := readListCode_spec (Img i) (c i) src (fun j ↦ (i, j)) d f (hpf i)
      (hImg_mem i θ hθ) (fun j ↦ rfl) (K i) [] List.nil_prefix
      (by simpa [K] using Finset.le_sup (f := fun ℓ ↦ (c i ℓ).length) (hImg_mem i θ hθ))
    simpa only [List.length_nil, Nat.cast_zero, add_zero] using hsp
  let μ : PMF Bool := PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then r₀ else r₁))
    (bernoulli_pmf_sum hr₀ hr₁ hr_sum)
  have hμ_true : (μ true).toReal = r₀ := by
    simp [μ, PMF.ofFintype_apply, ENNReal.toReal_ofReal hr₀]
  have hμ_false : (μ false).toReal = r₁ := by
    simp [μ, PMF.ofFintype_apply, ENNReal.toReal_ofReal hr₁]
  let t : FixedProto Θ Y (Fin 2 × ℕ) Bool := .rand μ fun b ↦ if b then tSub 0 else tSub 1
  refine ⟨src, t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; cases b <;> [exact (hsub_props 1).1; exact (hsub_props 0).1]
  · intro b; cases b <;> [exact (hsub_props 1).2.1; exact (hsub_props 0).2.1]
  · rw [FixedProto.toProto_rand, Proto.vdepth_rand]
    refine Finset.sup_le fun b _ ↦ ?_
    cases b <;> [exact (hsub_props 1).2.2.2.1; exact (hsub_props 0).2.2.2.1]
  · rw [FixedProto.toProto_rand, Proto.qdepth_rand]
    refine Finset.sup_le fun b _ ↦ ?_
    cases b <;> [exact (hsub_props 1).2.2.2.2.trans (hK_le 1);
      exact (hsub_props 0).2.2.2.2.trans (hK_le 0)]
  · have hacc_sub (i : Fin 2) : σ (vOf i) ≤ (tSub i).toProto.pAcc f exactVerifier q := by
      rw [Proto.pAcc_def]
      refine sum_le_sum fun θ _ ↦ ?_
      by_cases hθ : θ ∈ q.support
      · exact mul_le_mul_of_nonneg_left (hsub_spec i hθ).1 ENNReal.toReal_nonneg
      · have hq0 : q θ = 0 := (q.apply_eq_zero_iff θ).mpr hθ
        simp [hq0]
    have hpAcc_eq : t.toProto.pAcc f exactVerifier q =
        r₀ * (tSub 0).toProto.pAcc f exactVerifier q +
          r₁ * (tSub 1).toProto.pAcc f exactVerifier q := by
      simp only [t, Proto.pAcc_def, FixedProto.toProto_rand, Proto.acc_rand, Fintype.sum_bool,
        hμ_true, hμ_false, ite_true, ite_false, Bool.false_eq_true, mul_add, sum_add_distrib]
      congr 1 <;> rw [mul_sum] <;> refine sum_congr rfl fun θ _ ↦ by ring
    calc s ≤ ∑ v : V, (p₂ v).toReal * σ v := hp₂_cov
      _ = r₀ * σ v₀ + r₁ * σ v₁ := hp₂_sum σ
      _ ≤ r₀ * (tSub 0).toProto.pAcc f exactVerifier q +
            r₁ * (tSub 1).toProto.pAcc f exactVerifier q :=
          add_le_add (mul_le_mul_of_nonneg_left (hacc_sub 0) hr₀)
            (mul_le_mul_of_nonneg_left (hacc_sub 1) hr₁)
      _ = t.toProto.pAcc f exactVerifier q := hpAcc_eq.symm
  · have hec_sub (i : Fin 2) : (tSub i).toProto.pEcalls f exactVerifier q < H (vOf i) + 1 := by
      rw [Proto.pEcalls_def]
      have heq : ∑ θ : Θ, (q θ).toReal * (tSub i).toProto.ecalls f exactVerifier θ =
          ∑ θ : Θ, (q θ).toReal * ((c i (g θ (vOf i))).length : ℝ) := by
        refine sum_congr rfl fun θ _ ↦ ?_
        by_cases hθ : θ ∈ q.support
        · rw [(hsub_spec i hθ).2]
        · have hq0 : q θ = 0 := (q.apply_eq_zero_iff θ).mpr hθ
          simp [hq0]
      exact heq ▸ hexp_lt i
    have hpEcalls_eq : t.toProto.pEcalls f exactVerifier q =
        r₀ * (tSub 0).toProto.pEcalls f exactVerifier q +
          r₁ * (tSub 1).toProto.pEcalls f exactVerifier q := by
      simp only [t, Proto.pEcalls_def, FixedProto.toProto_rand, Proto.ecalls_rand,
        Fintype.sum_bool, hμ_true, hμ_false, ite_true, ite_false, Bool.false_eq_true, mul_add,
        sum_add_distrib]
      congr 1 <;> rw [mul_sum] <;> refine sum_congr rfl fun θ _ ↦ by ring
    have hlt_mix : r₀ * (tSub 0).toProto.pEcalls f exactVerifier q +
          r₁ * (tSub 1).toProto.pEcalls f exactVerifier q ≤
        r₀ * (H v₀ + 1) + r₁ * (H v₁ + 1) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hec_sub 0).le hr₀)
        (mul_le_mul_of_nonneg_left (hec_sub 1).le hr₁)
    have hr_mix : r₀ * (H v₀ + 1) + r₁ * (H v₁ + 1) = (∑ v : V, (p₂ v).toReal * H v) + 1 := by
      rw [hp₂_sum H]; linear_combination hr_sum
    have hent' : ∑ v : V, (pV v).toReal * H v ≤
        Rn f n q s + Real.logb 2 (Rn f n q s + 1) + 4 := by
      rw [← hW_I]; exact hent
    rw [hpEcalls_eq]
    linarith [hlt_mix, hr_mix, hp₂_ent, hent']

end Prop5Upper

/-! ### Graph Chromatic Entropy vs. Körner Entropy Upper Bound -/

section GraphEntropyBound

/-- **Proposition 5 graph entropy bound (`prop:general`, `app:calls`)**: for every finite
graph `G` and prior `q : PMF Θ`,
`chromaticEntropy G q ≤ kornerEntropy G q + log₂(kornerEntropy G q + 1) + 4`. -/
theorem prop5_Hchi_le_HK {Θ : Type*} [Fintype Θ]
    (G : SimpleGraph Θ) (q : PMF Θ) :
    chromaticEntropy G q ≤ kornerEntropy G q + Real.logb 2 (kornerEntropy G q + 1) + 4 := by
  classical
  have hne : Nonempty Θ := q.support_nonempty.elim fun θ _ ↦ ⟨θ⟩
  obtain ⟨W, hW_cov, hW_I⟩ := Rn_attained (graphIndAcc G) 0 q (graphIndAcc_exists G) le_rfl
  rw [Rn_zero_eq_kornerEntropy G q] at hW_I
  obtain ⟨V, _, _, pV, g, _, hmap, hent⟩ := sfrl_finite q W
  obtain ⟨vStar, hvStar, hHvStar⟩ :=
    exists_mem_support_le_expectation pV fun v ↦ pmfEntropyBase 2 (q.map fun θ ↦ g θ v)
  have hlist_cov_eq1 : listCov (graphIndAcc G) q W = 1 :=
    le_antisymm (listCov_le_one (graphIndAcc G) q W) hW_cov
  let σ : V → ℝ := fun v ↦ ∑ θ : Θ, (q θ).toReal * cov (graphIndAcc G) θ (g θ v).val
  have hσ_le (v : V) : σ v ≤ 1 :=
    q.sum_toReal_mul_le univ zero_le_one fun θ _ ↦ cov_le_one _ _ _
  have hσ_avg : ∑ v : V, (pV v).toReal * σ v = 1 := by
    rw [← hlist_cov_eq1, listCov_def]
    calc ∑ v : V, (pV v).toReal * σ v
        = ∑ θ : Θ, (q θ).toReal * ∑ v : V, (pV v).toReal * cov (graphIndAcc G) θ (g θ v).val := by
          simp_rw [σ, mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun θ _ ↦ sum_congr rfl fun v _ ↦ by ring
      _ = ∑ θ : Θ, (q θ).toReal * ∑ L : ListCand (GraphIndSet G) 0,
            (W θ L).toReal * cov (graphIndAcc G) θ L.val := by
          refine sum_congr rfl fun θ _ ↦ congrArg ((q θ).toReal * ·) ?_
          rw [← sum_fiberwise univ (g θ)
            fun v ↦ (pV v).toReal * cov (graphIndAcc G) θ (g θ v).val]
          refine sum_congr rfl fun L _ ↦ ?_
          rw [← hmap θ, pmf_map_toReal_eq, sum_mul]
          exact sum_congr rfl fun v hv ↦ by rw [(mem_filter.mp hv).2]
      _ = ∑ θ : Θ, ∑ L : ListCand (GraphIndSet G) 0,
            (q θ).toReal * (W θ L).toReal * cov (graphIndAcc G) θ L.val :=
          sum_congr rfl fun θ _ ↦ by rw [mul_sum]; exact sum_congr rfl fun L _ ↦ by ring
  have hσvStar : σ vStar = 1 :=
    pmf_sum_mul_eq_one_imp hσ_le hσ_avg ((pV.mem_support_iff vStar).mp hvStar)
  have hcov_q (θ : Θ) (hθ : θ ∈ q.support) : cov (graphIndAcc G) θ (g θ vStar).val = 1 :=
    pmf_sum_mul_eq_one_imp (fun θ' ↦ cov_le_one _ _ _) hσvStar ((q.mem_support_iff θ).mp hθ)
  let c : Θ → ListCand (GraphIndSet G) 0 ⊕ Θ := fun θ ↦
    if θ ∈ q.support then Sum.inl (g θ vStar) else Sum.inr θ
  have hprop : SimpleGraph.IsProperColoring G c := by
    rw [SimpleGraph.isProperColoring_def]
    intro u v huv heq
    by_cases hu : u ∈ q.support <;> by_cases hv : v ∈ q.support
    · simp only [c, hu, hv, ↓reduceIte, Sum.inl.injEq] at heq
      have hcu : Covers (graphIndAcc G) u (g u vStar).val := by
        by_contra hnc
        have h1 := hcov_q u hu
        rw [cov_of_not_covers hnc] at h1
        exact zero_ne_one h1
      have hcv : Covers (graphIndAcc G) v (g u vStar).val := by
        by_contra hnc
        have h1 := hcov_q v hv
        rw [← heq, cov_of_not_covers hnc] at h1
        exact zero_ne_one h1
      obtain ⟨Iu, hIu, hfu⟩ := hcu
      obtain ⟨Iv, hIv, hfv⟩ := hcv
      have hIeq : Iu = Iv := Finset.card_le_one.mp (g u vStar).card_le Iu hIu Iv hIv
      rw [graphIndAcc_eq_true] at hfu hfv
      rw [← hIeq] at hfv
      exact Iu.2 hfu hfv huv.ne huv
    · simp only [c, hu, hv, ↓reduceIte] at heq; exact absurd heq (by simp)
    · simp only [c, hu, hv, ↓reduceIte] at heq; exact absurd heq (by simp)
    · simp only [c, hu, hv, ↓reduceIte, Sum.inr.injEq] at heq; exact huv.ne heq
  have hcol_eq : coloringEntropy q c = pmfEntropyBase 2 (q.map fun θ ↦ g θ vStar) := by
    rw [coloringEntropy_def, pmfEntropyBase_def, pmfEntropyBase_def]
    congr 1
    rw [Fintype.sum_sum_type]
    have hright : ∑ θ' : Θ, Real.negMulLog ((q.map c (Sum.inr θ')).toReal) = 0 := by
      refine sum_eq_zero fun θ' _ ↦ ?_
      have hz : (q.map c (Sum.inr θ')).toReal = 0 := by
        rw [pmf_map_toReal_eq]
        refine sum_eq_zero fun θ hθ ↦ ?_
        have hceq := (mem_filter.mp hθ).2
        by_cases hqθ : θ ∈ q.support
        · have hcθ : c θ = Sum.inl (g θ vStar) := by dsimp [c]; split_ifs; rfl
          rw [hcθ] at hceq
          exact absurd hceq (by simp)
        · simp [(q.apply_eq_zero_iff θ).mpr hqθ]
      rw [hz, Real.negMulLog_zero]
    have hleft : ∑ L : ListCand (GraphIndSet G) 0,
          Real.negMulLog ((q.map c (Sum.inl L)).toReal) =
        ∑ L : ListCand (GraphIndSet G) 0,
          Real.negMulLog ((q.map (fun θ ↦ g θ vStar) L).toReal) := by
      refine sum_congr rfl fun L _ ↦ congrArg Real.negMulLog ?_
      rw [pmf_map_toReal_eq, pmf_map_toReal_eq, sum_filter, sum_filter]
      refine sum_congr rfl fun θ _ ↦ ?_
      by_cases hθ : θ ∈ q.support
      · have hcθ : c θ = Sum.inl (g θ vStar) := by dsimp [c]; split_ifs; rfl
        rw [hcθ]; simp
      · simp [(q.apply_eq_zero_iff θ).mpr hθ]
    rw [hleft, hright, add_zero]
  have hchi := chromaticEntropy_le_coloringEntropy G q hprop
  rw [hcol_eq] at hchi
  rw [hW_I] at hent
  linarith [hchi, hHvStar, hent]

end GraphEntropyBound

end Papers.arxiv_2610_12211

end

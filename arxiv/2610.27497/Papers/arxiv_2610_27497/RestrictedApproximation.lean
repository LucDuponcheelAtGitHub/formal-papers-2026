module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chance Sanford, "On a Notion of Density
   Related to Restricted Diophantine Approximation", arXiv:2610.27497v1,
   https://arxiv.org/abs/2610.27497v1. Original paper copyright (c) 2026 Chance Sanford, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27497.Defs
public import TauCeti.NumberTheory.DiophantineApproximation.Exponent

import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Restricted Diophantine Approximation and Restricted Irrationality Exponent

Formalizes Section 5 of *On a Notion of Density Related to Restricted Diophantine Approximation*
(`arXiv:2610.27497v1`, `main_generalized.tex`):

- **Restricted Dirichlet approximation (Theorem 7)**: for every subset
  $\mathcal{A} \subseteq \mathbb{N}^+$ of positive Diophantine density, every irrational
  $\xi \in \mathbb{R}$, and every $0 < \delta < \delta(\mathcal{A})$, there are infinitely many
  $(u, v) \in \mathbb{Z} \times \mathcal{A}$ with $|\xi - u/v| < v^{-(1+\delta)}$
  (`infinite_restricted_approx_of_lt_diophantineDensity` and
  `infinite_restricted_approx_mem_of_lt_diophantineDensity`).
- **Restricted irrationality exponent**: defines `restrictedIrrationalityExponent`, proves
  monotonicity in the denominator set, vanishing on finite sets, the lower bound $1$ on infinite
  sets, and coincidence with `TauCeti.irrationalityExponent` on $\mathbb{N}^+$ for irrational
  $\xi$.
- **Lower bound via Diophantine density (Corollary 1)**: establishes $\mu_{\mathcal{A}}(\xi) \ge
  1 + \delta(\mathcal{A})$ whenever $\delta(\mathcal{A}) > 0$ and $\xi$ is irrational
  (`one_add_diophantineDensity_le_restrictedIrrationalityExponent`).

## Main declarations

- `Papers.arxiv_2610_27497.infinite_restricted_approx_of_lt_diophantineDensity`,
  `Papers.arxiv_2610_27497.infinite_restricted_approx_mem_of_lt_diophantineDensity`: infinitely
  many restricted rational approximations with exponent $1 + \delta$ when
  $0 < \delta < \delta(\mathcal{A})$.
- `Papers.arxiv_2610_27497.restrictedIrrationalityExponent`,
  `Papers.arxiv_2610_27497.restrictedIrrationalityExponent_def`,
  `Papers.arxiv_2610_27497.le_restrictedIrrationalityExponent`,
  `Papers.arxiv_2610_27497.restrictedIrrationalityExponent_le_iff`,
  `Papers.arxiv_2610_27497.restrictedIrrationalityExponent_mono`,
  `Papers.arxiv_2610_27497.restrictedIrrationalityExponent_eq_zero_of_finite`,
  `Papers.arxiv_2610_27497.restrictedIrrationalityExponent_empty`,
  `Papers.arxiv_2610_27497.one_le_restrictedIrrationalityExponent_of_infinite`,
  `Papers.arxiv_2610_27497.restrictedIrrationalityExponent_univ_eq_irrationalityExponent`:
  restricted irrationality exponent and its basic API.
- `Papers.arxiv_2610_27497.one_add_diophantineDensity_le_restrictedIrrationalityExponent`,
  `Papers.arxiv_2610_27497.ofReal_one_add_diophantineDensity_le_restrictedIrrationalityExponent`:
  lower bound $\mu_{\mathcal{A}}(\xi) \ge 1 + \delta(\mathcal{A})$ for $\delta(\mathcal{A}) > 0$
  and irrational $\xi$.

## Source correspondence

- `main_generalized.tex` (Section 5, lines 560–631):
  - Theorem 7 (lines 562–607): `infinite_restricted_approx_of_lt_diophantineDensity`,
    `infinite_restricted_approx_mem_of_lt_diophantineDensity`.
  - Restricted irrationality exponent definition (lines 609–615):
    `restrictedIrrationalityExponent`, `restrictedIrrationalityExponent_def`,
    `le_restrictedIrrationalityExponent`, `restrictedIrrationalityExponent_le_iff`,
    `restrictedIrrationalityExponent_mono`,
    `restrictedIrrationalityExponent_eq_zero_of_finite`,
    `restrictedIrrationalityExponent_empty`,
    `one_le_restrictedIrrationalityExponent_of_infinite`,
    `restrictedIrrationalityExponent_univ_eq_irrationalityExponent`.
  - Corollary 1 (lines 619–631):
    `one_add_diophantineDensity_le_restrictedIrrationalityExponent`,
    `ofReal_one_add_diophantineDensity_le_restrictedIrrationalityExponent`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2610_27497

/-! ### Restricted Diophantine Approximation -/

section RestrictedApproximation

private lemma nonempty_of_diophantineDensity_pos {A : Set ℕ+} (hA : 0 < diophantineDensity A) :
    A.Nonempty := by
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty] at hnot
  subst hnot
  rw [diophantineDensity_empty] at hA
  exact lt_irrefl 0 hA

private lemma irrational_absurd_of_frequently_distInt_le {ξ : ℝ} (hξ : Irrational ξ)
    (v : ℕ+) {C δ' : ℝ} (hδ' : 0 < δ')
    (hfreq : ∃ᶠ k in atTop,
      Real.distInt ((v : ℝ) * ((ξ.convergent k).num : ℝ) / ((ξ.convergent k).den : ℝ)) ≤
        C * ((ξ.convergent k).den : ℝ) ^ (-δ')) : False := by
  have hpow_lim : Tendsto (fun d : ℕ ↦ C * (d : ℝ) ^ (-δ')) atTop (𝓝 0) := by
    have hp := (tendsto_rpow_neg_atTop hδ').comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using hp.const_mul C
  have herr_lim : Tendsto (fun d : ℕ ↦ ((v : ℕ) : ℝ) / (d : ℝ) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (2 : ℕ)) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hsq
  have hden_tend : Tendsto (fun k : ℕ ↦ (ξ.convergent k).den) atTop atTop :=
    Real.tendsto_den_convergent hξ
  have hdist_zero : Real.distInt ((v : ℝ) * ξ) = 0 := by
    refine le_antisymm ?_ (Real.distInt_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have h_all : ∀ᶠ d : ℕ in atTop,
        C * (d : ℝ) ^ (-δ') < ε / 2 ∧ ((v : ℕ) : ℝ) / (d : ℝ) ^ 2 < ε / 2 :=
      (hpow_lim.eventually (gt_mem_nhds (half_pos hε))).and
        (herr_lim.eventually (gt_mem_nhds (half_pos hε)))
    obtain ⟨M, hM⟩ := eventually_atTop.mp h_all
    obtain ⟨k, hdist_k, hkM⟩ := (hfreq.and_eventually (hden_tend.eventually_ge_atTop M)).exists
    obtain ⟨hC_lt, herr_lt⟩ := hM (ξ.convergent k).den hkM
    have hdist_r : Real.distInt ((v : ℝ) * (ξ.convergent k : ℝ)) ≤
        C * ((ξ.convergent k).den : ℝ) ^ (-δ') := by
      rw [Rat.cast_def, ← mul_div_assoc]
      exact hdist_k
    have hconv_err : |ξ - (ξ.convergent k : ℝ)| ≤ 1 / ((ξ.convergent k).den : ℝ) ^ 2 := by
      have hle := Real.abs_sub_convergent_le ξ k
      have hmono : ((ξ.convergent k).den : ℝ) ≤ ((ξ.convergent (k + 1)).den : ℝ) := by
        exact_mod_cast Real.monotone_den_convergent ξ k.le_succ
      have hd_pos : (0 : ℝ) < ((ξ.convergent k).den : ℝ) := by
        exact_mod_cast (ξ.convergent k).pos
      refine hle.trans (one_div_le_one_div_of_le (by positivity) ?_)
      rw [sq]
      exact mul_le_mul_of_nonneg_left hmono hd_pos.le
    have hv_nonneg : 0 ≤ (v : ℝ) := Nat.cast_nonneg _
    have htri : Real.distInt ((v : ℝ) * ξ) ≤
        Real.distInt ((v : ℝ) * (ξ.convergent k : ℝ)) +
          |(v : ℝ) * ξ - (v : ℝ) * (ξ.convergent k : ℝ)| := by
      calc Real.distInt ((v : ℝ) * ξ)
          = Real.distInt ((v : ℝ) * (ξ.convergent k : ℝ) +
              ((v : ℝ) * ξ - (v : ℝ) * (ξ.convergent k : ℝ))) := by ring_nf
        _ ≤ Real.distInt ((v : ℝ) * (ξ.convergent k : ℝ)) +
            Real.distInt ((v : ℝ) * ξ - (v : ℝ) * (ξ.convergent k : ℝ)) :=
            Real.distInt_add_le _ _
        _ ≤ Real.distInt ((v : ℝ) * (ξ.convergent k : ℝ)) +
            |(v : ℝ) * ξ - (v : ℝ) * (ξ.convergent k : ℝ)| := by
            gcongr
            simpa using Real.distInt_le_abs_sub_int _ 0
    have hdiff_lt : |(v : ℝ) * ξ - (v : ℝ) * (ξ.convergent k : ℝ)| < ε / 2 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hv_nonneg]
      calc (v : ℝ) * |ξ - (ξ.convergent k : ℝ)|
          ≤ (v : ℝ) * (1 / ((ξ.convergent k).den : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hconv_err hv_nonneg
        _ = ((v : ℕ) : ℝ) / ((ξ.convergent k).den : ℝ) ^ 2 := by ring
        _ < ε / 2 := herr_lt
    linarith
  obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp hdist_zero
  have hvR : ((v : ℕ) : ℝ) ≠ 0 := by exact_mod_cast v.pos.ne'
  exact hξ.ne_rat ((m : ℚ) / (v : ℕ)) <| by
    push_cast
    exact (eq_div_iff hvR).mpr (by linarith)

/-- **Restricted Dirichlet approximation (Theorem 7)**: if $\mathcal{A} \subseteq
\mathbb{N}^+$ has positive Diophantine density $\delta(\mathcal{A}) > 0$, then for every
irrational $\xi \in \mathbb{R}$ and $0 < \delta < \delta(\mathcal{A})$, there exist infinitely many
pairs $(u, v) \in \mathbb{Z} \times \mathcal{A}$ satisfying $|\xi - u/v| < v^{-(1+\delta)}$. -/
theorem infinite_restricted_approx_of_lt_diophantineDensity
    {A : Set ℕ+} (hA : 0 < diophantineDensity A) {ξ : ℝ} (hξ : Irrational ξ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδA : δ < diophantineDensity A) :
    {(u, v) : ℤ × A |
      |ξ - (u : ℝ) / ((v : ℕ+) : ℕ)| < (((v : ℕ+) : ℕ) : ℝ) ^ (-(1 + δ))}.Infinite := by
  intro hfin
  obtain ⟨δ', hδδ', hδ'A⟩ := exists_between hδA
  have hδ'0 : 0 < δ' := hδ0.trans hδδ'
  have hδ'_lt_one : δ' < 1 := hδ'A.trans_le (diophantineDensity_le_one A)
  have hAne : A.Nonempty := nonempty_of_diophantineDensity_pos hA
  obtain ⟨C, hCpos, q₀, _, hq₀⟩ :=
    (isDiophantineExp_of_lt_diophantineDensity hAne hδ'A).exists_pos_const
  obtain ⟨M₁, hM₁⟩ := (hfin.image (fun x : ℤ × A ↦ ((x.2 : ℕ+) : ℕ))).bddAbove
  have hgrow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (δ' - δ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hδδ')).comp tendsto_natCast_atTop_atTop
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hgrow.eventually_gt_atTop (C + 1))
  let M₀ : ℕ := max M₁ M₂
  have hden_tend : Tendsto (fun k : ℕ ↦ (ξ.convergent k).den) atTop atTop :=
    Real.tendsto_den_convergent hξ
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hden_tend.eventually_ge_atTop (q₀ : ℕ))
  have hchoose : ∀ k : {k : ℕ // K ≤ k}, ∃ v ∈ A, (v : ℕ) < (ξ.convergent k.1).den ∧
      Real.distInt ((v : ℝ) * ((ξ.convergent k.1).num : ℝ) / ((ξ.convergent k.1).den : ℝ)) ≤
        C * ((ξ.convergent k.1).den : ℝ) ^ (-δ') := by
    intro k
    let q : ℕ+ := ⟨(ξ.convergent k.1).den, (ξ.convergent k.1).pos⟩
    have hcop : IsCoprime (ξ.convergent k.1).num (q : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact (ξ.convergent k.1).reduced
    exact hq₀ (ξ.convergent k.1).num q hcop (hK k.1 k.2)
  have hle_M₀ : ∀ k : {k : ℕ // K ≤ k}, ((hchoose k).choose : ℕ) ≤ M₀ := by
    intro k
    by_contra! hgt
    let v : A := ⟨(hchoose k).choose, (hchoose k).choose_spec.1⟩
    have hvq : ((v : ℕ+) : ℕ) < (ξ.convergent k.1).den := (hchoose k).choose_spec.2.1
    have hdist_le : Real.distInt
        (((v : ℕ+) : ℝ) * ((ξ.convergent k.1).num : ℝ) / ((ξ.convergent k.1).den : ℝ)) ≤
        C * ((ξ.convergent k.1).den : ℝ) ^ (-δ') := (hchoose k).choose_spec.2.2
    obtain ⟨u, hu⟩ := Real.exists_int_distInt_eq
      (((v : ℕ+) : ℝ) * ((ξ.convergent k.1).num : ℝ) / ((ξ.convergent k.1).den : ℝ))
    have hv_pos : (0 : ℝ) < (((v : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (v : ℕ+).pos
    have hv_one : (1 : ℝ) ≤ (((v : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (v : ℕ+).pos
    have hq_pos : (0 : ℝ) < ((ξ.convergent k.1).den : ℝ) := by
      exact_mod_cast (ξ.convergent k.1).pos
    have hvqR : (((v : ℕ+) : ℕ) : ℝ) < ((ξ.convergent k.1).den : ℝ) := by exact_mod_cast hvq
    have hconv_err : |ξ - (ξ.convergent k.1 : ℝ)| ≤ 1 / ((ξ.convergent k.1).den : ℝ) ^ 2 := by
      have hle := Real.abs_sub_convergent_le ξ k.1
      have hmono : ((ξ.convergent k.1).den : ℝ) ≤ ((ξ.convergent (k.1 + 1)).den : ℝ) := by
        exact_mod_cast Real.monotone_den_convergent ξ k.1.le_succ
      refine hle.trans (one_div_le_one_div_of_le (by positivity) ?_)
      rw [sq]
      exact mul_le_mul_of_nonneg_left hmono hq_pos.le
    have hrat_err :
        |(ξ.convergent k.1 : ℝ) - (u : ℝ) / ((v : ℕ+) : ℕ)| ≤
          C * ((ξ.convergent k.1).den : ℝ) ^ (-δ') / (((v : ℕ+) : ℕ) : ℝ) := by
      have hsub : (ξ.convergent k.1 : ℝ) - (u : ℝ) / ((v : ℕ+) : ℕ) =
          (((v : ℕ+) : ℝ) * ((ξ.convergent k.1).num : ℝ) / ((ξ.convergent k.1).den : ℝ) -
            (u : ℝ)) / (((v : ℕ+) : ℕ) : ℝ) := by
        rw [Rat.cast_def]
        field_simp [hv_pos.ne', hq_pos.ne']
      rw [hsub, abs_div, abs_of_pos hv_pos, ← hu]
      exact div_le_div_of_nonneg_right hdist_le hv_pos.le
    have h1 : 1 / ((ξ.convergent k.1).den : ℝ) ^ 2 ≤
        (((v : ℕ+) : ℕ) : ℝ) ^ (-(1 + δ')) := by
      have hsq_le : 1 / ((ξ.convergent k.1).den : ℝ) ^ 2 ≤ 1 / (((v : ℕ+) : ℕ) : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (sq_le_sq' (by linarith) hvqR.le)
      have hrpow_sq : 1 / (((v : ℕ+) : ℕ) : ℝ) ^ 2 = (((v : ℕ+) : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
        rw [one_div, Real.rpow_neg hv_pos.le, Real.rpow_two]
      have hrpow_exp : (((v : ℕ+) : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤
          (((v : ℕ+) : ℕ) : ℝ) ^ (-(1 + δ')) :=
        Real.rpow_le_rpow_of_exponent_le hv_one (by linarith)
      linarith
    have h2 : C * ((ξ.convergent k.1).den : ℝ) ^ (-δ') / (((v : ℕ+) : ℕ) : ℝ) ≤
        C * (((v : ℕ+) : ℕ) : ℝ) ^ (-(1 + δ')) := by
      have hpow_q : ((ξ.convergent k.1).den : ℝ) ^ (-δ') ≤
          (((v : ℕ+) : ℕ) : ℝ) ^ (-δ') :=
        Real.rpow_le_rpow_of_nonpos hv_pos hvqR.le (neg_nonpos.mpr hδ'0.le)
      have hdiv_eq : (((v : ℕ+) : ℕ) : ℝ) ^ (-δ') / (((v : ℕ+) : ℕ) : ℝ) =
          (((v : ℕ+) : ℕ) : ℝ) ^ (-(1 + δ')) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hv_pos]
        congr 1
        ring
      calc C * ((ξ.convergent k.1).den : ℝ) ^ (-δ') / (((v : ℕ+) : ℕ) : ℝ)
          ≤ C * (((v : ℕ+) : ℕ) : ℝ) ^ (-δ') / (((v : ℕ+) : ℕ) : ℝ) := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_q hCpos.le) hv_pos.le
        _ = C * ((((v : ℕ+) : ℕ) : ℝ) ^ (-δ') / (((v : ℕ+) : ℕ) : ℝ)) := by ring
        _ = C * (((v : ℕ+) : ℕ) : ℝ) ^ (-(1 + δ')) := by rw [hdiv_eq]
    have hC1_lt : C + 1 < (((v : ℕ+) : ℕ) : ℝ) ^ (δ' - δ) :=
      hM₂ ((v : ℕ+) : ℕ) ((le_max_right M₁ M₂).trans hgt.le)
    have hmain : |ξ - (u : ℝ) / ((v : ℕ+) : ℕ)| <
        (((v : ℕ+) : ℕ) : ℝ) ^ (-(1 + δ)) := by
      have htri : |ξ - (u : ℝ) / ((v : ℕ+) : ℕ)| ≤
          |ξ - (ξ.convergent k.1 : ℝ)| + |(ξ.convergent k.1 : ℝ) - (u : ℝ) / ((v : ℕ+) : ℕ)| :=
        abs_sub_le _ _ _
      have hrpow_pos : 0 < (((v : ℕ+) : ℕ) : ℝ) ^ (-(1 + δ')) := Real.rpow_pos_of_pos hv_pos _
      have hexp_eq : (((v : ℕ+) : ℕ) : ℝ) ^ (δ' - δ) * (((v : ℕ+) : ℕ) : ℝ) ^ (-(1 + δ')) =
          (((v : ℕ+) : ℕ) : ℝ) ^ (-(1 + δ)) := by
        rw [← Real.rpow_add hv_pos]
        congr 1
        ring
      calc |ξ - (u : ℝ) / ((v : ℕ+) : ℕ)|
          ≤ (C + 1) * (((v : ℕ+) : ℕ) : ℝ) ^ (-(1 + δ')) := by linarith
        _ < (((v : ℕ+) : ℕ) : ℝ) ^ (δ' - δ) * (((v : ℕ+) : ℕ) : ℝ) ^ (-(1 + δ')) :=
            mul_lt_mul_of_pos_right hC1_lt hrpow_pos
        _ = (((v : ℕ+) : ℕ) : ℝ) ^ (-(1 + δ)) := hexp_eq
    have hv_le : ((v : ℕ+) : ℕ) ≤ M₁ := hM₁ ⟨(u, v), hmain, rfl⟩
    have hv_eq : ((v : ℕ+) : ℕ) = ((hchoose k).choose : ℕ) := rfl
    exact hgt.not_ge (hv_eq ▸ hv_le.trans (le_max_left M₁ M₂))
  let f : {k : ℕ // K ≤ k} → {v : ℕ+ // (v : ℕ) ≤ M₀} :=
    fun k ↦ ⟨(hchoose k).choose, hle_M₀ k⟩
  have hM₀_fin : Finite {v : ℕ+ // (v : ℕ) ≤ M₀} :=
    Finite.of_injective (fun v : {v : ℕ+ // (v : ℕ) ≤ M₀} ↦ (⟨(v.1 : ℕ), v.2⟩ : Set.Iic M₀))
      fun _ _ hab ↦ Subtype.ext (PNat.coe_injective (Subtype.mk.inj hab))
  have hK_inf : Infinite {k : ℕ // K ≤ k} :=
    (Set.infinite_of_forall_exists_gt (s := Set.Ici K) fun m ↦
      ⟨max m K + 1, (le_max_right m K).trans (Nat.le_succ _),
        Nat.lt_succ_of_le (le_max_left m K)⟩).to_subtype
  obtain ⟨v₀, hv₀_inf⟩ := Finite.exists_infinite_fiber f
  have hfreq : ∃ᶠ k in atTop,
      Real.distInt ((v₀.1 : ℝ) * ((ξ.convergent k).num : ℝ) / ((ξ.convergent k).den : ℝ)) ≤
        C * ((ξ.convergent k).den : ℝ) ^ (-δ') := by
    rw [frequently_atTop]
    intro N
    let T : Set {k : ℕ // K ≤ k} := f ⁻¹' {v₀}
    have hT_inf : T.Infinite := Set.infinite_coe_iff.mp hv₀_inf
    have hfin_lt : {k : {k : ℕ // K ≤ k} | k.1 < N}.Finite :=
      ((Set.finite_lt_nat N).preimage (fun _ _ _ _ hab ↦ Subtype.ext hab)).subset fun _ hk ↦ hk
    obtain ⟨k, hkT, hkN⟩ := (hT_inf.sdiff hfin_lt).nonempty
    have hv_eq : (hchoose k).choose = v₀.1 := congrArg Subtype.val hkT
    refine ⟨k.1, not_lt.mp hkN, ?_⟩
    simpa only [hv_eq] using (hchoose k).choose_spec.2.2
  exact irrational_absurd_of_frequently_distInt_le hξ v₀.1 hδ'0 hfreq

/-- Membership-predicate form of `infinite_restricted_approx_of_lt_diophantineDensity`:
under the same hypotheses, infinitely many pairs $(u, v) \in \mathbb{Z} \times \mathbb{N}^+$
satisfy $v \in \mathcal{A}$ and $|\xi - u/v| < v^{-(1+\delta)}$. -/
theorem infinite_restricted_approx_mem_of_lt_diophantineDensity
    {A : Set ℕ+} (hA : 0 < diophantineDensity A) {ξ : ℝ} (hξ : Irrational ξ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδA : δ < diophantineDensity A) :
    {(u, v) : ℤ × ℕ+ | v ∈ A ∧ |ξ - (u : ℝ) / (v : ℕ)| < ((v : ℕ) : ℝ) ^ (-(1 + δ))}.Infinite := by
  have hinf := infinite_restricted_approx_of_lt_diophantineDensity hA hξ hδ0 hδA
  let embed : ℤ × A → ℤ × ℕ+ := fun x ↦ (x.1, (x.2 : ℕ+))
  have hinj : Function.Injective embed := fun _ _ h ↦
    Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
  refine (hinf.image hinj.injOn).mono ?_
  rintro _ ⟨⟨u, v⟩, huv, rfl⟩
  exact ⟨v.2, huv⟩

end RestrictedApproximation

/-! ### Restricted Irrationality Exponent and Lower Bound -/

section RestrictedIrrationalityExponent

/-- The *restricted irrationality exponent* $\mu_{\mathcal{A}}(\xi)$ of $\xi \in \mathbb{R}$
with respect to $\mathcal{A} \subseteq \mathbb{N}^+$: the supremum in $\mathbb{R}_{\ge 0}^\infty$
of all $\mu \in \mathbb{R}$ for which $|\xi - p/q| < q^{-\mu}$ has infinitely many solutions
$(p, q) \in \mathbb{Z} \times \mathcal{A}$. -/
@[expose]
noncomputable def restrictedIrrationalityExponent (A : Set ℕ+) (ξ : ℝ) : ℝ≥0∞ :=
  ⨆ (μ : ℝ) (_ : {(p, q) : ℤ × A |
    |ξ - (p : ℝ) / ((q : ℕ+) : ℕ)| < (((q : ℕ+) : ℕ) : ℝ) ^ (-μ)}.Infinite),
    ENNReal.ofReal μ

/-- Definitional unfolding of `restrictedIrrationalityExponent`. -/
theorem restrictedIrrationalityExponent_def (A : Set ℕ+) (ξ : ℝ) :
    restrictedIrrationalityExponent A ξ =
      ⨆ (μ : ℝ) (_ : {(p, q) : ℤ × A |
        |ξ - (p : ℝ) / ((q : ℕ+) : ℕ)| < (((q : ℕ+) : ℕ) : ℝ) ^ (-μ)}.Infinite),
        ENNReal.ofReal μ :=
  rfl

/-- An exponent $\mu$ admitting infinitely many restricted rational approximations
$|\xi - p/q| < q^{-\mu}$ with $(p, q) \in \mathbb{Z} \times \mathcal{A}$ satisfies
$\mathrm{ENNReal.ofReal}\,\mu \le \mu_{\mathcal{A}}(\xi)$. -/
theorem le_restrictedIrrationalityExponent {A : Set ℕ+} {ξ μ : ℝ}
    (h : {(p, q) : ℤ × A |
      |ξ - (p : ℝ) / ((q : ℕ+) : ℕ)| < (((q : ℕ+) : ℕ) : ℝ) ^ (-μ)}.Infinite) :
    ENNReal.ofReal μ ≤ restrictedIrrationalityExponent A ξ :=
  le_iSup_of_le μ <| le_iSup_of_le h le_rfl

/-- Upper-bound characterization of `restrictedIrrationalityExponent`:
$\mu_{\mathcal{A}}(\xi) \le a$ if and only if every exponent $\mu$ with infinitely many restricted
approximations maps below $a$. -/
theorem restrictedIrrationalityExponent_le_iff {A : Set ℕ+} {ξ : ℝ} {a : ℝ≥0∞} :
    restrictedIrrationalityExponent A ξ ≤ a ↔
      ∀ μ : ℝ, {(p, q) : ℤ × A |
        |ξ - (p : ℝ) / ((q : ℕ+) : ℕ)| < (((q : ℕ+) : ℕ) : ℝ) ^ (-μ)}.Infinite →
        ENNReal.ofReal μ ≤ a := by
  simp [restrictedIrrationalityExponent_def]

/-- Monotonicity of `restrictedIrrationalityExponent` in the denominator set:
if $\mathcal{A} \subseteq \mathcal{B}$, then $\mu_{\mathcal{A}}(\xi) \le \mu_{\mathcal{B}}(\xi)$. -/
theorem restrictedIrrationalityExponent_mono {A B : Set ℕ+} (hAB : A ⊆ B) (ξ : ℝ) :
    restrictedIrrationalityExponent A ξ ≤ restrictedIrrationalityExponent B ξ := by
  rw [restrictedIrrationalityExponent_le_iff]
  intro μ hμ
  refine le_restrictedIrrationalityExponent ?_
  let lift : ℤ × A → ℤ × B := fun x ↦ (x.1, ⟨x.2.1, hAB x.2.2⟩)
  have hinj : Function.Injective lift := fun _ _ h ↦
    Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Subtype.mk.inj (Prod.mk.inj h).2))
  refine (hμ.image hinj.injOn).mono ?_
  rintro _ ⟨⟨p, q⟩, hpq, rfl⟩
  exact hpq

/-- For every finite subset $\mathcal{A} \subseteq \mathbb{N}^+$ and $\xi \in \mathbb{R}$,
the restricted irrationality exponent vanishes: $\mu_{\mathcal{A}}(\xi) = 0$. -/
theorem restrictedIrrationalityExponent_eq_zero_of_finite {A : Set ℕ+} (hA : A.Finite) (ξ : ℝ) :
    restrictedIrrationalityExponent A ξ = 0 := by
  refine le_antisymm ?_ zero_le
  rw [restrictedIrrationalityExponent_le_iff]
  intro μ hμ
  exfalso
  let proj : ℤ × A → ℤ × ℕ+ := fun x ↦ (x.1, (x.2 : ℕ+))
  have hinj : Function.Injective proj := fun _ _ h ↦
    Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
  have hcover : (⋃ q ∈ A, (fun p : ℤ ↦ (p, q)) '' Set.Icc
      ⌊((q : ℕ) : ℝ) * (ξ - ((q : ℕ) : ℝ) ^ (-μ))⌋
      ⌈((q : ℕ) : ℝ) * (ξ + ((q : ℕ) : ℝ) ^ (-μ))⌉).Finite :=
    hA.biUnion fun q _ ↦ (Set.finite_Icc _ _).image _
  have hsub : proj '' {(p, q) : ℤ × A |
      |ξ - (p : ℝ) / ((q : ℕ+) : ℕ)| < (((q : ℕ+) : ℕ) : ℝ) ^ (-μ)} ⊆
      ⋃ q ∈ A, (fun p : ℤ ↦ (p, q)) '' Set.Icc
        ⌊((q : ℕ) : ℝ) * (ξ - ((q : ℕ) : ℝ) ^ (-μ))⌋
        ⌈((q : ℕ) : ℝ) * (ξ + ((q : ℕ) : ℝ) ^ (-μ))⌉ := by
    rintro _ ⟨⟨p, q⟩, hpq, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨(q : ℕ+), q.2, ⟨p, ?_, rfl⟩⟩
    have hq_pos : (0 : ℝ) < (((q : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (q : ℕ+).pos
    have hdiv : ξ - (p : ℝ) / ((q : ℕ+) : ℕ) =
        ((((q : ℕ+) : ℕ) : ℝ) * ξ - (p : ℝ)) / (((q : ℕ+) : ℕ) : ℝ) := by
      field_simp [hq_pos.ne']
    have hpq' : |ξ - (p : ℝ) / ((q : ℕ+) : ℕ)| < (((q : ℕ+) : ℕ) : ℝ) ^ (-μ) := hpq
    rw [hdiv, abs_div, abs_of_pos hq_pos, div_lt_iff₀ hq_pos] at hpq'
    have hmul : |(((q : ℕ+) : ℕ) : ℝ) * ξ - (p : ℝ)| <
        (((q : ℕ+) : ℕ) : ℝ) * (((q : ℕ+) : ℕ) : ℝ) ^ (-μ) := by
      simpa only [mul_comm] using hpq'
    obtain ⟨hlo, hhi⟩ := abs_sub_lt_iff.mp hmul
    refine ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
  exact hμ ((hcover.subset hsub).of_finite_image hinj.injOn)

/-- The empty set has restricted irrationality exponent $0$. -/
@[simp]
theorem restrictedIrrationalityExponent_empty (ξ : ℝ) :
    restrictedIrrationalityExponent ∅ ξ = 0 :=
  restrictedIrrationalityExponent_eq_zero_of_finite Set.finite_empty ξ

/-- Every infinite subset $\mathcal{A} \subseteq \mathbb{N}^+$ satisfies
$1 \le \mu_{\mathcal{A}}(\xi)$ for every $\xi \in \mathbb{R}$. -/
theorem one_le_restrictedIrrationalityExponent_of_infinite {A : Set ℕ+} (hA : A.Infinite)
    (ξ : ℝ) : 1 ≤ restrictedIrrationalityExponent A ξ := by
  rw [← ENNReal.ofReal_one]
  refine le_restrictedIrrationalityExponent ?_
  intro hfin
  apply hA
  refine (hfin.image (fun x : ℤ × A ↦ (x.2 : ℕ+))).subset fun q hq ↦ ?_
  let p : ℤ := round (((q : ℕ) : ℝ) * ξ)
  refine ⟨(p, ⟨q, hq⟩), ?_, rfl⟩
  have hq_pos : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
  have hround : |((q : ℕ) : ℝ) * ξ - (p : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have hdiv : |ξ - (p : ℝ) / (q : ℕ)| ≤ 1 / (2 * ((q : ℕ) : ℝ)) := by
    have heq : ξ - (p : ℝ) / (q : ℕ) = (((q : ℕ) : ℝ) * ξ - (p : ℝ)) / ((q : ℕ) : ℝ) := by
      field_simp [hq_pos.ne']
    rw [heq, abs_div, abs_of_pos hq_pos]
    calc |((q : ℕ) : ℝ) * ξ - (p : ℝ)| / ((q : ℕ) : ℝ)
        ≤ (1 / 2) / ((q : ℕ) : ℝ) := div_le_div_of_nonneg_right hround hq_pos.le
      _ = 1 / (2 * ((q : ℕ) : ℝ)) := by ring
  have hlt : 1 / (2 * ((q : ℕ) : ℝ)) < ((q : ℕ) : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_lt_one_div_of_lt hq_pos (by linarith)
  exact hdiv.trans_lt hlt

/-- For every irrational $\xi \in \mathbb{R}$, the restricted irrationality exponent with respect to
$\mathbb{N}^+$ agrees with the ordinary irrationality exponent `TauCeti.irrationalityExponent`. -/
theorem restrictedIrrationalityExponent_univ_eq_irrationalityExponent
    {ξ : ℝ} (hξ : Irrational ξ) :
    restrictedIrrationalityExponent Set.univ ξ = TauCeti.irrationalityExponent ξ := by
  refine le_antisymm ?_ ?_
  · rw [restrictedIrrationalityExponent_le_iff]
    intro μ hμ
    rcases le_or_gt μ 0 with hμ0 | hμ0
    · rw [ENNReal.ofReal_eq_zero.mpr hμ0]
      exact zero_le
    · let φ : ℤ × (Set.univ : Set ℕ+) → ℚ := fun x ↦ (x.1 : ℚ) / (((x.2 : ℕ+) : ℕ) : ℚ)
      have hrat_inf : {r : ℚ | |ξ - (r : ℝ)| < (r.den : ℝ) ^ (-μ)}.Infinite := by
        let S := {(p, q) : ℤ × (Set.univ : Set ℕ+) |
          |ξ - (p : ℝ) / ((q : ℕ+) : ℕ)| < (((q : ℕ+) : ℕ) : ℝ) ^ (-μ)}
        have himg_sub : φ '' S ⊆ {r : ℚ | |ξ - (r : ℝ)| < (r.den : ℝ) ^ (-μ)} := by
          rintro r ⟨⟨p, q⟩, hpq, rfl⟩
          have hden_le : (((p : ℚ) / (((q : ℕ+) : ℕ) : ℚ)).den) ≤ ((q : ℕ+) : ℕ) := by
            have hdvd := Rat.den_dvd p (((q : ℕ+) : ℕ) : ℤ)
            rw [Rat.divInt_eq_div] at hdvd
            exact Nat.le_of_dvd (q : ℕ+).pos (Int.natCast_dvd_natCast.mp hdvd)
          have hr_pos : (0 : ℝ) < (((p : ℚ) / (((q : ℕ+) : ℕ) : ℚ)).den : ℝ) := by
            exact_mod_cast Rat.pos _
          have hrpow_le : (((q : ℕ+) : ℕ) : ℝ) ^ (-μ) ≤
              (((p : ℚ) / (((q : ℕ+) : ℕ) : ℚ)).den : ℝ) ^ (-μ) :=
            Real.rpow_le_rpow_of_nonpos hr_pos (by exact_mod_cast hden_le) (neg_nonpos.mpr hμ0.le)
          have hcast : (((p : ℚ) / (((q : ℕ+) : ℕ) : ℚ) : ℚ) : ℝ) =
              (p : ℝ) / ((q : ℕ+) : ℕ) := by
            push_cast
            rfl
          rw [Set.mem_ofPred_eq, hcast]
          exact hpq.trans_le hrpow_le
        have himg_inf : (φ '' S).Infinite := by
          intro himg_fin
          have hfiber_fin : ∀ r ∈ φ '' S,
              {x : ℤ × (Set.univ : Set ℕ+) | x ∈ S ∧ φ x = r}.Finite := by
            intro r _
            have hne : 0 < |ξ - (r : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (hξ.ne_rat r))
            have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-μ)) atTop (𝓝 0) :=
              (tendsto_rpow_neg_atTop hμ0).comp tendsto_natCast_atTop_atTop
            obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hne))
            let π : ℤ × (Set.univ : Set ℕ+) → ℕ := fun x ↦ ((x.2 : ℕ+) : ℕ)
            have hinj_on : Set.InjOn π {x : ℤ × (Set.univ : Set ℕ+) | x ∈ S ∧ φ x = r} := by
              intro x hx y hy hxy
              have hq_eq : x.2 = y.2 := Subtype.ext (PNat.coe_injective hxy)
              have hq_ne : ((((x.2 : ℕ+) : ℕ) : ℚ)) ≠ 0 := by
                exact_mod_cast (x.2 : ℕ+).pos.ne'
              have hx_num : (x.1 : ℚ) = r * (((x.2 : ℕ+) : ℕ) : ℚ) := by
                have hφx : (x.1 : ℚ) / (((x.2 : ℕ+) : ℕ) : ℚ) = r := hx.2
                exact (div_eq_iff hq_ne).mp hφx
              have hy_num : (y.1 : ℚ) = r * (((x.2 : ℕ+) : ℕ) : ℚ) := by
                have hφy : (y.1 : ℚ) / (((y.2 : ℕ+) : ℕ) : ℚ) = r := hy.2
                rw [← hq_eq] at hφy
                exact (div_eq_iff hq_ne).mp hφy
              have hp_eq : x.1 = y.1 := Int.cast_injective (hx_num.trans hy_num.symm)
              exact Prod.ext hp_eq hq_eq
            have hπ_sub : π '' {x : ℤ × (Set.univ : Set ℕ+) | x ∈ S ∧ φ x = r} ⊆ Set.Iio N := by
              rintro _ ⟨⟨p, q⟩, ⟨hpq, hφ⟩, rfl⟩
              by_contra hlt
              simp only [Set.mem_Iio, not_lt] at hlt
              have hsmall : (((q : ℕ+) : ℕ) : ℝ) ^ (-μ) < |ξ - (r : ℝ)| := hN _ hlt
              have hcast : (p : ℝ) / ((q : ℕ+) : ℕ) = (r : ℝ) := by
                have := congrArg (Rat.cast : ℚ → ℝ) hφ
                simpa [φ] using this
              have hpq' : |ξ - (r : ℝ)| < (((q : ℕ+) : ℕ) : ℝ) ^ (-μ) := hcast ▸ hpq
              exact (hpq'.trans hsmall).false
            exact ((Set.finite_Iio N).subset hπ_sub).of_finite_image hinj_on
          have hS_eq : S = ⋃ r ∈ φ '' S, {x : ℤ × (Set.univ : Set ℕ+) | x ∈ S ∧ φ x = r} := by
            ext x
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
            exact ⟨fun hx ↦ ⟨φ x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
          exact hμ (show S.Finite from hS_eq ▸ himg_fin.biUnion hfiber_fin)
        exact himg_inf.mono himg_sub
      exact TauCeti.le_irrationalityExponent_of_liouvilleWith
        hrat_inf.liouvilleWith_of_abs_sub_lt_rpow_neg
  · rw [TauCeti.irrationalityExponent_eq_iSup_infinite]
    refine iSup₂_le fun μ hμ ↦ ?_
    refine le_restrictedIrrationalityExponent ?_
    let lift : ℚ → ℤ × (Set.univ : Set ℕ+) :=
      fun r ↦ (r.num, ⟨⟨r.den, r.pos⟩, Set.mem_univ _⟩)
    have hinj : Function.Injective lift := fun a b hab ↦ by
      have h1 : a.num = b.num := congrArg Prod.fst hab
      have h2 : a.den = b.den :=
        congrArg (fun x : ℤ × (Set.univ : Set ℕ+) ↦ ((x.2 : ℕ+) : ℕ)) hab
      exact Rat.ext h1 h2
    refine (hμ.image hinj.injOn).mono ?_
    rintro _ ⟨r, hr, rfl⟩
    change |ξ - (r.num : ℝ) / (r.den : ℕ)| < ((r.den : ℕ) : ℝ) ^ (-μ)
    rwa [← Rat.cast_def]

/-- **Lower bound on restricted irrationality exponent**: if $\mathcal{A} \subseteq \mathbb{N}^+$
satisfies $\delta(\mathcal{A}) > 0$ and $\xi \in \mathbb{R}$ is irrational, then
$1 + \delta(\mathcal{A}) \le \mu_{\mathcal{A}}(\xi)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem one_add_diophantineDensity_le_restrictedIrrationalityExponent
    {A : Set ℕ+} (hA : 0 < diophantineDensity A) {ξ : ℝ} (hξ : Irrational ξ) :
    1 + ENNReal.ofReal (diophantineDensity A) ≤ restrictedIrrationalityExponent A ξ := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  rcases le_or_gt c 1 with hc1 | hc1
  · let δ : ℝ := diophantineDensity A / 2
    have hδ0 : 0 < δ := half_pos hA
    have hδA : δ < diophantineDensity A := half_lt_self hA
    have hinf := infinite_restricted_approx_of_lt_diophantineDensity hA hξ hδ0 hδA
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + δ) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact hc1.trans (h1.trans (le_restrictedIrrationalityExponent hinf))
  · have hctop : c ≠ ⊤ := hc.ne_top
    let δ : ℝ := c.toReal - 1
    have hδ0 : 0 < δ := by
      have hto : (1 : ℝ) < c.toReal := by
        simpa only [ENNReal.toReal_one] using
          (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hctop).mpr hc1
      linarith
    have hcs : c = 1 + ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hδ0.le]
      simp [δ, ENNReal.ofReal_toReal hctop]
    have hδA : δ < diophantineDensity A := by
      rw [hcs] at hc
      have hlt : ENNReal.ofReal δ < ENNReal.ofReal (diophantineDensity A) :=
        (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mp hc
      exact (ENNReal.ofReal_lt_ofReal_iff hA).mp hlt
    have hinf := infinite_restricted_approx_of_lt_diophantineDensity hA hξ hδ0 hδA
    have hce : c = ENNReal.ofReal (1 + δ) := by
      rw [hcs, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hδ0.le]
    rw [hce]
    exact le_restrictedIrrationalityExponent hinf

/-- Real-cast lower bound on the restricted irrationality exponent: if $\mathcal{A} \subseteq
\mathbb{N}^+$ satisfies $\delta(\mathcal{A}) > 0$ and $\xi \in \mathbb{R}$ is irrational, then
$\mathrm{ENNReal.ofReal}\,(1 + \delta(\mathcal{A})) \le \mu_{\mathcal{A}}(\xi)$. -/
theorem ofReal_one_add_diophantineDensity_le_restrictedIrrationalityExponent
    {A : Set ℕ+} (hA : 0 < diophantineDensity A) {ξ : ℝ} (hξ : Irrational ξ) :
    ENNReal.ofReal (1 + diophantineDensity A) ≤ restrictedIrrationalityExponent A ξ := by
  rw [ENNReal.ofReal_add zero_le_one hA.le, ENNReal.ofReal_one]
  exact one_add_diophantineDensity_le_restrictedIrrationalityExponent hA hξ

end RestrictedIrrationalityExponent

end Papers.arxiv_2610_27497

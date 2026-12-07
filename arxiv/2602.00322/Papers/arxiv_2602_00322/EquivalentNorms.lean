module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alejandro Villegas Acuña,
   "Bourgain-Morrey sequence spaces: structural properties, relations to classical $\ell^{p}$
   spaces and duality", arXiv:2602.00322, https://arxiv.org/abs/2602.00322. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00322.Duality
public import Papers.arxiv_2602_00322.RawNormCounterexamples
public import Papers.arxiv_2602_00322.Structural
public import Papers.arxiv_2602_00322.TransConv

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Equivalent Norms on $\ell^p$, the Boundary Case $q = \infty$, and Block Space Collapse at $r = p$

This module formalizes Section 5 and Corollary 6.8 (together with Theorem 2.3 and Corollary 2.3.1)
of Villegas Acuña (`arXiv:2602.00322v2`) under standard Lean axioms:

* **Theorem 2.3 (Exact collapse at $r = p$)**: for $1 \le p < q \le \infty$,
  $\ell^p_{q, p}(\mathbb{Z}) = \ell^p(\mathbb{Z})$ with exact scalar relation
  $\|x\|_{\ell^p_{q, p}} = C_{p, q} \|x\|_{\ell^p}$, where
  $C_{p, q} = (1 - 2^{p/q - 1})^{-1/p}$ (`dyadicSelfConst`,
  `BourgainMorreySeq.norm_eq_const_mul_norm_toLp_self`, `BourgainMorreySeq.equivLpSelf`).
* **Corollary 5.1 (Inherited properties at $r = p$)**: completeness, separability, density of
  $c_{00}(\mathbb{Z})$, unconditional Schauder basis expansion, reflexivity for $1 < p < \infty$,
  dual identification $(\ell^p_{q, p})^* \simeq \ell^{p'}$
  (`BourgainMorreySeq.dualEquivLpConjSelf`), and isometric operator-norm transfer
  (`BourgainMorreySeq.conjByEquivLpSelf`, `BourgainMorreySeq.continuous_conj_equivLpSelf_iff`).
* **Corollaries 2.3.1 & 5.2 (Three uncountable families of equivalent norms on $\ell^p$)**:
  for $1 \le p < \infty$, the dyadic (`lpDyadicFamilyNorm`), scale-normalized centered
  (`centeredNorm`), and scale-normalized dyadic-length (`dyadicLengthNorm`) families indexed by
  $q \in (p, \infty)$ each form an uncountable collection of pairwise distinct equivalent norms
  on $\ell^p(\mathbb{Z})$ (`uncountable_dyadicFamilyNorms`, `uncountable_centeredFamilyNorms`,
  `uncountable_dyadicLengthFamilyNorms`). We also record that the literal unnormalized centered
  and dyadic-length expressions at $r = p$ diverge to $\infty$ on every nonzero $x \in \ell^p$
  (`centeredENormRaw_eq_top_of_self`, `dyadicLengthENormRaw_eq_top_of_self`).
* **Remark 5.4 (Hilbertian case $p = r = 2$)**: $\ell^2_{q, 2}(\mathbb{Z})$ satisfies the
  parallelogram law (`BourgainMorreySeq.parallelogram_law_two`).
* **Proposition 5.5 & Remark 5.6 (Boundary case $q = \infty$)**: for $1 \le p < \infty$ and
  $1 \le r < \infty$, $\ell^p_{\infty, r}(\mathbb{Z}) = \ell^r(\mathbb{Z})$ with explicit
  two-sided norm bounds (`qInftyConst`, `memBourgainMorrey_qInfty_iff`,
  `BourgainMorreySeq.norm_qInfty_bounds`, `BourgainMorreySeq.equivLpOfQInfty`), dual
  identification (`BourgainMorreySeq.dualEquivLpConjOfQInfty`), and reflexivity for $1 < r < \infty$
  even when $p = 1$ (`BourgainMorreySeq.surjective_inclusionInDoubleDual_qInfty`).
* **Corollary 6.8 & Remark 6.9 (Block space identification at $r = p$)**: for $1 < p < q < \infty$
  with Hölder conjugates $p', q'$, $\mathrm{h}^{p'}_{q', p'}(\mathbb{Z}) = \ell^{p'}(\mathbb{Z})$
  with exact norm $\|y\|_{\mathrm{h}^{p'}_{q', p'}} = C_{p, q}^{-1} \|y\|_{\ell^{p'}}$
  (`memBlockSpace_self_iff`, `BlockSpace.norm_eq_inv_const_mul_norm_lp_self`,
  `BlockSpace.equivLpConjSelf`), yielding an uncountable family of distinct equivalent block norms
  on $\ell^{p'}(\mathbb{Z})$ (`uncountable_blockNorms_lpConj`).
-/

@[expose] public noncomputable section

open scoped ENNReal NNReal Topology
open Filter

namespace Papers.arxiv_2602_00322

/-! ### Helper identities and uncountability utility -/

private theorem p_toReal_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp

private theorem p_div_q_sub_one_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (q : ℝ≥0∞) :
    p.toReal / q.toReal - 1 = p.toReal * (q⁻¹.toReal - p⁻¹.toReal) := by
  have hp_pos : 0 < p.toReal := p_toReal_pos hp
  have hp_inv : p⁻¹.toReal = p.toReal⁻¹ := ENNReal.toReal_inv p
  have hq_inv : q⁻¹.toReal = q.toReal⁻¹ := ENNReal.toReal_inv q
  rw [hp_inv, hq_inv, mul_sub, div_eq_mul_inv, mul_inv_cancel₀ hp_pos.ne']

private theorem p_div_q_sub_one_neg {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞) :
    p.toReal / q.toReal - 1 < 0 := by
  rw [p_div_q_sub_one_eq hp q]
  exact mul_neg_of_pos_of_neg (p_toReal_pos hp) (inv_toReal_sub_inv_toReal_neg hpq)

private theorem uncountable_Ioi_real (a : ℝ) : ¬ (Set.Ioi a).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioi_real, not_le]
  exact Cardinal.aleph0_lt_continuum

private theorem uncountable_range_Ioi {α : Type*} (a : ℝ) {f : ℝ → α}
    (hf : Set.InjOn f (Set.Ioi a)) :
    ¬ (Set.range fun q : Set.Ioi a ↦ f q.1).Countable := by
  intro hc
  have h1 : Countable (Set.range fun q : Set.Ioi a ↦ f q.1) := hc.to_subtype
  have hinj : Function.Injective (fun q : Set.Ioi a ↦
      (⟨f q.1, ⟨q, rfl⟩⟩ : Set.range fun q : Set.Ioi a ↦ f q.1)) :=
    fun q₁ q₂ h ↦ Subtype.ext (hf q₁.2 q₂.2 (congr_arg Subtype.val h))
  have h2 : Countable (Set.Ioi a) := hinj.countable
  exact uncountable_Ioi_real a (Set.countable_coe_iff.mp h2)

/-! ### Section 1: Theorem 2.3 — Exact collapse $\ell^p_{q, p}(\mathbb{Z}) = \ell^p(\mathbb{Z})$ -/

section Theorem23

/-- Multiplicative norm constant $C_{p, q} = (1 - 2^{p/q - 1})^{-1/p}$ relating
$\|\cdot\|_{\ell^p_{q, p}}$ and $\|\cdot\|_{\ell^p}$ for $1 \le p < q \le \infty$. -/
def dyadicSelfConst (p q : ℝ≥0∞) : ℝ :=
  (1 - (2 : ℝ) ^ (p.toReal / q.toReal - 1)) ^ (-1 / p.toReal)

/-- Explicit unfolding of `dyadicSelfConst`. -/
theorem dyadicSelfConst_def (p q : ℝ≥0∞) :
    dyadicSelfConst p q = (1 - (2 : ℝ) ^ (p.toReal / q.toReal - 1)) ^ (-1 / p.toReal) := rfl

/-- Positivity of $C_{p, q}$ for $1 \le p < q \le \infty$. -/
theorem dyadicSelfConst_pos {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞) :
    0 < dyadicSelfConst p q := by
  rw [dyadicSelfConst_def]
  have hlt : (2 : ℝ) ^ (p.toReal / q.toReal - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (p_div_q_sub_one_neg hpq hp)
  exact Real.rpow_pos_of_pos (sub_pos.mpr hlt) _

/-- Geometric series representation
$C_{p, q} = \left(\sum_{j=0}^\infty (2^{p/q - 1})^j\right)^{1/p}$ for $1 \le p < q \le \infty$. -/
theorem dyadicSelfConst_eq_tsum_rpow {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞) :
    dyadicSelfConst p q =
      (∑' j : ℕ, ((2 : ℝ) ^ (p.toReal / q.toReal - 1)) ^ j) ^ (1 / p.toReal) := by
  have hlt : (2 : ℝ) ^ (p.toReal / q.toReal - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (p_div_q_sub_one_neg hpq hp)
  have hsub_pos : 0 < 1 - (2 : ℝ) ^ (p.toReal / q.toReal - 1) := sub_pos.mpr hlt
  rw [dyadicSelfConst_def, tsum_geometric_of_lt_one (by positivity) hlt,
    Real.inv_rpow hsub_pos.le, ← Real.rpow_neg hsub_pos.le, neg_div]

/-- Identification of $C_{p, q}$ with the dyadic norm of the canonical unit vector $e^0$:
$C_{p, q} = \|e^0\|_{\ell^p_{q, p}}$. -/
theorem dyadicSelfConst_eq_norm_unitVec_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpq : p < q) (hp : p ≠ ∞) :
    dyadicSelfConst p q = ‖BourgainMorreySeq.unitVec (r := p) hpq 0‖ := by
  rw [BourgainMorreySeq.norm_unitVec_zero_eq hpq hp, dyadicSelfConst_def, p_div_q_sub_one_eq hp q]

/-- Lower bound $1 \le C_{p, q}$ for $1 \le p < q \le \infty$. -/
theorem one_le_dyadicSelfConst {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞) :
    1 ≤ dyadicSelfConst p q := by
  rw [dyadicSelfConst_eq_norm_unitVec_zero hpq hp]
  exact BourgainMorreySeq.one_le_norm_unitVec hpq 0

/-- Strict anti-monotonicity of $q \mapsto C_{p, q}$ on $(p, \infty)$. -/
theorem strictAntiOn_dyadicSelfConst {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    StrictAntiOn (fun q : ℝ ↦ dyadicSelfConst p (ENNReal.ofReal q)) (Set.Ioi p.toReal) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hp_pos : 0 < p.toReal := p_toReal_pos hp
  have hq₁_pos : 0 < q₁ := hp_pos.trans hq₁
  have hq₂_pos : 0 < q₂ := hq₁_pos.trans hlt
  have hq₁_toReal : (ENNReal.ofReal q₁).toReal = q₁ := ENNReal.toReal_ofReal hq₁_pos.le
  have hq₂_toReal : (ENNReal.ofReal q₂).toReal = q₂ := ENNReal.toReal_ofReal hq₂_pos.le
  dsimp only
  rw [dyadicSelfConst_def, dyadicSelfConst_def, hq₁_toReal, hq₂_toReal]
  have hdiv : p.toReal / q₂ < p.toReal / q₁ := div_lt_div_of_pos_left hp_pos hq₁_pos hlt
  have hdiv1 : p.toReal / q₁ < 1 := (div_lt_one hq₁_pos).mpr hq₁
  have hrpow_lt : (2 : ℝ) ^ (p.toReal / q₂ - 1) < (2 : ℝ) ^ (p.toReal / q₁ - 1) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have hlt1 : (2 : ℝ) ^ (p.toReal / q₁ - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsub_pos₁ : 0 < 1 - (2 : ℝ) ^ (p.toReal / q₁ - 1) := sub_pos.mpr hlt1
  have hsub_lt : 1 - (2 : ℝ) ^ (p.toReal / q₁ - 1) < 1 - (2 : ℝ) ^ (p.toReal / q₂ - 1) := by
    linarith
  have hneg : -1 / p.toReal < 0 := div_neg_of_neg_of_pos (by norm_num) hp_pos
  exact Real.rpow_lt_rpow_of_neg hsub_pos₁ hsub_lt hneg

/-- **Theorem 2.3 (Set equality)**: for $1 \le p < q \le \infty$, a sequence belongs to
$\ell^p_{q, p}(\mathbb{Z})$ if and only if it belongs to $\ell^p(\mathbb{Z})$. -/
theorem memBourgainMorrey_self_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞)
    (x : ℤ → ℝ) : MemBourgainMorrey p q p x ↔ Memℓp x p :=
  memBourgainMorrey_iff_memℓp_of_le le_rfl hpq hp

namespace BourgainMorreySeq

/-- **Theorem 2.3 (Exact multiplicative norm identity)**: for $1 \le p < q \le \infty$ and every
$x \in \ell^p_{q, p}(\mathbb{Z})$, $\|x\|_{\ell^p_{q, p}} = C_{p, q} \|x\|_{\ell^p}$. -/
theorem norm_eq_const_mul_norm_toLp_self {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q p) :
    ‖x‖ = dyadicSelfConst p q * ‖BourgainMorreySeq.toLp x‖ := by
  have hp_pos : 0 < p.toReal := p_toReal_pos hp
  have hrpow_x : (∑' l : ℤ, |x l| ^ p.toReal) = ‖BourgainMorreySeq.toLp x‖ ^ p.toReal := by
    rw [lp.norm_rpow_eq_tsum hp_pos]
    exact tsum_congr fun l ↦ by simp [Real.norm_eq_abs]
  have hinner : ∀ j : ℕ,
      (∑' k : ℤ,
        ((2 : ℝ) ^ j) ^ (p.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
          (∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal) ^ (p.toReal / p.toReal)) =
      ((2 : ℝ) ^ (p.toReal / q.toReal - 1)) ^ j * ‖BourgainMorreySeq.toLp x‖ ^ p.toReal := by
    intro j
    have hterm : ∀ k : ℤ,
        ((2 : ℝ) ^ j) ^ (p.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
          (∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal) ^ (p.toReal / p.toReal) =
        ((2 : ℝ) ^ (p.toReal / q.toReal - 1)) ^ j *
          ∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal := by
      intro k
      rw [div_self hp_pos.ne', Real.rpow_one, ← p_div_q_sub_one_eq hp q, two_pow_rpow_eq]
    simp_rw [hterm]
    rw [tsum_mul_left,
      tsum_sum_dyadicInterval (fun l ↦ Real.rpow_nonneg (abs_nonneg _) _) j, hrpow_x]
  rw [norm_eq_tsum_rpow hp hp x]
  simp_rw [hinner]
  rw [tsum_mul_right,
    Real.mul_rpow (tsum_nonneg fun j ↦ by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
    ← dyadicSelfConst_eq_tsum_rpow hpq hp,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- **Theorem 2.3 (Banach-space isomorphism)**: canonical continuous linear equivalence
$\ell^p_{q, p}(\mathbb{Z}) \simeq_L \ell^p(\mathbb{Z})$ for $1 \le p < q \le \infty$. -/
def equivLpSelf {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞) :
    BourgainMorreySeq p q p ≃L[ℝ] lp (fun _ : ℤ ↦ ℝ) p :=
  let ofLpSelf : lp (fun _ : ℤ ↦ ℝ) p →L[ℝ] BourgainMorreySeq p q p :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ ⟨⇑y, (memBourgainMorrey_self_iff hpq hp ⇑y).mpr (lp.memℓp y)⟩
        map_add' := fun _ _ ↦ by ext k; rfl
        map_smul' := fun _ _ ↦ by ext k; rfl }
      (dyadicSelfConst p q)
      (fun y ↦ by
        let x : BourgainMorreySeq p q p :=
          ⟨⇑y, (memBourgainMorrey_self_iff hpq hp ⇑y).mpr (lp.memℓp y)⟩
        have hto : BourgainMorreySeq.toLp x = y := by ext k; rfl
        exact (norm_eq_const_mul_norm_toLp_self hpq hp x).trans_le (by rw [hto]))
  ContinuousLinearEquiv.equivOfInverse
    (BourgainMorreySeq.toLp (p := p) (q := q) (r := p))
    ofLpSelf
    (fun x ↦ by ext k; rfl)
    (fun y ↦ by ext k; rfl)

/-- Coordinate evaluation of `equivLpSelf`. -/
@[simp, grind =]
theorem equivLpSelf_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q p) (k : ℤ) :
    equivLpSelf hpq hp x k = x k := rfl

/-- Coordinate evaluation of `(equivLpSelf).symm`. -/
@[simp, grind =]
theorem equivLpSelf_symm_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞)
    (y : lp (fun _ : ℤ ↦ ℝ) p) (k : ℤ) :
    (equivLpSelf hpq hp).symm y k = y k := rfl

/-- Exact norm of `(equivLpSelf).symm y` in terms of `‖y‖`. -/
theorem norm_equivLpSelf_symm {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞)
    (y : lp (fun _ : ℤ ↦ ℝ) p) :
    ‖(equivLpSelf hpq hp).symm y‖ = dyadicSelfConst p q * ‖y‖ := by
  have h := norm_eq_const_mul_norm_toLp_self hpq hp ((equivLpSelf hpq hp).symm y)
  have hto : BourgainMorreySeq.toLp ((equivLpSelf hpq hp).symm y) = y := by ext k; rfl
  rwa [hto] at h

end BourgainMorreySeq

end Theorem23

/-! ### Section 2: Corollary 5.1 — Inherited properties at $r = p$ -/

section Corollary51

namespace BourgainMorreySeq

/-- Unconditional Schauder basis expansion $x = \sum_{k \in \mathbb{Z}} x(k) e^k$ in
$\ell^p_{q, p}(\mathbb{Z})$ for $1 \le p < q \le \infty$. -/
theorem hasSum_unitVec_self {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q p) :
    HasSum (fun k : ℤ ↦ x k • unitVec (p := p) (q := q) (r := p) hpq k) x := by
  rw [HasSum]
  have h := tendsto_finsetProj hp x
  refine h.congr fun A ↦ ?_
  exact finsetProj_eq_sum_unitVec hpq A x

/-- Uniqueness of coordinates in an unconditional expansion along $\{e^k\}_{k \in \mathbb{Z}}$ in
$\ell^p_{q, p}(\mathbb{Z})$. -/
theorem eq_of_hasSum_unitVec_self {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q)
    {c : ℤ → ℝ} {x : BourgainMorreySeq p q p}
    (hc : HasSum (fun k : ℤ ↦ c k • unitVec (p := p) (q := q) (r := p) hpq k) x) (k : ℤ) :
    c k = x k := by
  have heval := hc.map (evalCLM k) (evalCLM k).continuous
  have hterm : (fun m : ℤ ↦ evalCLM k (c m • unitVec (p := p) (q := q) (r := p) hpq m)) =
      fun m : ℤ ↦ if m = k then c k else 0 := by
    ext m
    rw [evalCLM_apply, smul_apply, unitVec_apply, mul_ite, mul_one, mul_zero]
    by_cases hmk : m = k
    · simp [hmk]
    · simp [hmk, Ne.symm hmk]
  change HasSum
    (fun m : ℤ ↦ evalCLM k (c m • unitVec (p := p) (q := q) (r := p) hpq m)) (x k) at heval
  rw [hterm] at heval
  exact (hasSum_ite_eq k (c k)).unique heval

/-- **Corollary 5.1(1)**: for $1 \le p < q \le \infty$, $\ell^p_{q, p}(\mathbb{Z})$ inherits
completeness, separability, density of $c_{00}(\mathbb{Z})$, and the unconditional Schauder
basis $\{e^k\}_{k \in \mathbb{Z}}$ from $\ell^p(\mathbb{Z})$. -/
theorem banach_properties_self {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞) :
    CompleteSpace (BourgainMorreySeq p q p) ∧
      TopologicalSpace.SeparableSpace (BourgainMorreySeq p q p) ∧
      DenseRange (ofFinitelySupported (p := p) (q := q) (r := p) hpq) ∧
      (∀ x : BourgainMorreySeq p q p,
        HasSum (fun k : ℤ ↦ x k • unitVec (p := p) (q := q) (r := p) hpq k) x) :=
  ⟨inferInstance, separableSpace hpq hp, denseRange_ofFinitelySupported hpq hp,
    fun x ↦ hasSum_unitVec_self hpq hp x⟩

/-- **Corollary 5.1(2a) (Reflexivity)**: for $1 < p < q \le \infty$, $\ell^p_{q, p}(\mathbb{Z})$
is reflexive, inherited directly from $\ell^p(\mathbb{Z})$ via `equivLpSelf`. -/
theorem surjective_inclusionInDoubleDual_self {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hpq : p < q) (hp : p ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (BourgainMorreySeq p q p)) :=
  (ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff (equivLpSelf hpq hp)).mpr
    (lp.surjective_inclusionInDoubleDual hp₁ hp)

/-- **Corollary 5.1(2b) (Dual space)**: for $1 \le p < q \le \infty$ with Hölder conjugate $p'$,
the continuous dual $(\ell^p_{q, p}(\mathbb{Z}))^*$ is continuously linearly isomorphic to
$\ell^{p'}(\mathbb{Z})$ via $f \mapsto (f(e^k))_{k \in \mathbb{Z}}$. -/
def dualEquivLpConjSelf {p q p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p']
    (hpq : p < q) (hp : p ≠ ∞) :
    StrongDual ℝ (BourgainMorreySeq p q p) ≃L[ℝ] lp (fun _ : ℤ ↦ ℝ) p' :=
  let precompEquiv :
      StrongDual ℝ (BourgainMorreySeq p q p) ≃L[ℝ] StrongDual ℝ (lp (fun _ : ℤ ↦ ℝ) p) :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.precomp ℝ (equivLpSelf hpq hp).symm.toContinuousLinearMap)
      (ContinuousLinearMap.precomp ℝ (equivLpSelf hpq hp).toContinuousLinearMap)
      (fun f ↦ by ext x; rfl)
      (fun g ↦ by ext y; rfl)
  precompEquiv.trans (lp.dualEquiv ℝ ℤ p' p hp).symm.toContinuousLinearEquiv

/-- Coordinate evaluation of `dualEquivLpConjSelf`:
$((\mathrm{dualEquivLpConjSelf})\,f)(k) = f(e^k)$. -/
@[simp, grind =]
theorem dualEquivLpConjSelf_apply {p q p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [p.HolderConjugate p'] (hpq : p < q) (hp : p ≠ ∞)
    (f : StrongDual ℝ (BourgainMorreySeq p q p)) (k : ℤ) :
    dualEquivLpConjSelf (p' := p') hpq hp f k = f (unitVec hpq k) := by
  change (lp.dualEquiv ℝ ℤ p' p hp).symm
      (f.comp (equivLpSelf hpq hp).symm.toContinuousLinearMap) k = f (unitVec hpq k)
  rw [lp.dualEquiv_symm_apply]
  exact congr_arg f (by
    ext l
    simp [equivLpSelf_symm_apply, unitVec_apply, lp.single_apply, Pi.single_apply])

/-- Exact dual norm scaling:
$\|\mathrm{dualEquivLpConjSelf}\, f\|_{\ell^{p'}} = C_{p, q} \|f\|_{(\ell^p_{q, p})^*}$. -/
theorem norm_dualEquivLpConjSelf {p q p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [p.HolderConjugate p'] (hpq : p < q) (hp : p ≠ ∞)
    (f : StrongDual ℝ (BourgainMorreySeq p q p)) :
    ‖dualEquivLpConjSelf (p' := p') hpq hp f‖ = dyadicSelfConst p q * ‖f‖ := by
  have hC : 0 < dyadicSelfConst p q := dyadicSelfConst_pos hpq hp
  change ‖(lp.dualEquiv ℝ ℤ p' p hp).symm
      (f.comp (equivLpSelf hpq hp).symm.toContinuousLinearMap)‖ = dyadicSelfConst p q * ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  let g : StrongDual ℝ (lp (fun _ : ℤ ↦ ℝ) p) :=
    f.comp (equivLpSelf hpq hp).symm.toContinuousLinearMap
  change ‖g‖ = dyadicSelfConst p q * ‖f‖
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC.le (norm_nonneg f)) fun y ↦ ?_
    have h1 := f.le_opNorm ((equivLpSelf hpq hp).symm y)
    rw [norm_equivLpSelf_symm hpq hp y] at h1
    calc ‖g y‖ = ‖f ((equivLpSelf hpq hp).symm y)‖ := rfl
      _ ≤ ‖f‖ * (dyadicSelfConst p q * ‖y‖) := h1
      _ = dyadicSelfConst p q * ‖f‖ * ‖y‖ := by ring
  · have hbound : ‖f‖ ≤ (dyadicSelfConst p q)⁻¹ * ‖g‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      have hx : (equivLpSelf hpq hp).symm (equivLpSelf hpq hp x) = x :=
        (equivLpSelf hpq hp).symm_apply_apply x
      have h1 := g.le_opNorm (equivLpSelf hpq hp x)
      have hnorm : ‖x‖ = dyadicSelfConst p q * ‖equivLpSelf hpq hp x‖ :=
        norm_eq_const_mul_norm_toLp_self hpq hp x
      have hgy : g (equivLpSelf hpq hp x) = f x := by
        change f ((equivLpSelf hpq hp).symm (equivLpSelf hpq hp x)) = f x
        rw [hx]
      rw [hgy] at h1
      have heq : ‖equivLpSelf hpq hp x‖ = (dyadicSelfConst p q)⁻¹ * ‖x‖ := by
        rw [hnorm, inv_mul_cancel_left₀ hC.ne']
      rw [heq] at h1
      calc ‖f x‖ ≤ ‖g‖ * ((dyadicSelfConst p q)⁻¹ * ‖x‖) := h1
        _ = (dyadicSelfConst p q)⁻¹ * ‖g‖ * ‖x‖ := by ring
    calc dyadicSelfConst p q * ‖f‖
        ≤ dyadicSelfConst p q * ((dyadicSelfConst p q)⁻¹ * ‖g‖) :=
          mul_le_mul_of_nonneg_left hbound hC.le
      _ = ‖g‖ := mul_inv_cancel_left₀ hC.ne' ‖g‖

/-- **Corollary 5.1(3a) (Isometric operator conjugation)**: because
$\|\cdot\|_{\ell^p_{q, p}} = C_{p, q} \|\cdot\|_{\ell^p}$ is an exact scalar multiple of the
$\ell^p$ norm, conjugation by `equivLpSelf` gives a linear isometry equivalence between
bounded operators on $\ell^p(\mathbb{Z})$ and bounded operators on $\ell^p_{q, p}(\mathbb{Z})$. -/
def conjByEquivLpSelf {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞) :
    (lp (fun _ : ℤ ↦ ℝ) p →L[ℝ] lp (fun _ : ℤ ↦ ℝ) p) ≃ₗᵢ[ℝ]
      (BourgainMorreySeq p q p →L[ℝ] BourgainMorreySeq p q p) where
  toFun T :=
    (equivLpSelf hpq hp).symm.toContinuousLinearMap.comp
      (T.comp (equivLpSelf hpq hp).toContinuousLinearMap)
  invFun S :=
    (equivLpSelf hpq hp).toContinuousLinearMap.comp
      (S.comp (equivLpSelf hpq hp).symm.toContinuousLinearMap)
  map_add' T₁ T₂ := by ext x k; simp
  map_smul' c T := by ext x k; simp
  left_inv T := by ext y k; simp
  right_inv S := by ext x k; simp
  norm_map' T := by
    have hC : 0 < dyadicSelfConst p q := dyadicSelfConst_pos hpq hp
    let S : BourgainMorreySeq p q p →L[ℝ] BourgainMorreySeq p q p :=
      (equivLpSelf hpq hp).symm.toContinuousLinearMap.comp
        (T.comp (equivLpSelf hpq hp).toContinuousLinearMap)
    change ‖S‖ = ‖T‖
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
      have h1 : ‖S x‖ = dyadicSelfConst p q * ‖T (equivLpSelf hpq hp x)‖ :=
        norm_equivLpSelf_symm hpq hp (T (equivLpSelf hpq hp x))
      have h2 := T.le_opNorm (equivLpSelf hpq hp x)
      have h3 : ‖x‖ = dyadicSelfConst p q * ‖equivLpSelf hpq hp x‖ :=
        norm_eq_const_mul_norm_toLp_self hpq hp x
      calc ‖S x‖ = dyadicSelfConst p q * ‖T (equivLpSelf hpq hp x)‖ := h1
        _ ≤ dyadicSelfConst p q * (‖T‖ * ‖equivLpSelf hpq hp x‖) :=
            mul_le_mul_of_nonneg_left h2 hC.le
        _ = ‖T‖ * (dyadicSelfConst p q * ‖equivLpSelf hpq hp x‖) := by ring
        _ = ‖T‖ * ‖x‖ := by rw [← h3]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun y ↦ ?_
      let x : BourgainMorreySeq p q p := (equivLpSelf hpq hp).symm y
      have hSx : S x = (equivLpSelf hpq hp).symm (T y) := by
        change (equivLpSelf hpq hp).symm (T (equivLpSelf hpq hp ((equivLpSelf hpq hp).symm y))) = _
        rw [(equivLpSelf hpq hp).apply_symm_apply]
      have h1 : dyadicSelfConst p q * ‖T y‖ = ‖S x‖ := by
        rw [hSx, norm_equivLpSelf_symm hpq hp (T y)]
      have h2 : ‖S x‖ ≤ ‖S‖ * (dyadicSelfConst p q * ‖y‖) := by
        simpa [x, norm_equivLpSelf_symm hpq hp y] using S.le_opNorm x
      have hmul : dyadicSelfConst p q * ‖T y‖ ≤ dyadicSelfConst p q * (‖S‖ * ‖y‖) := by
        linarith
      exact le_of_mul_le_mul_left hmul hC

/-- Evaluation of `conjByEquivLpSelf`. -/
@[simp, grind =]
theorem conjByEquivLpSelf_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞)
    (T : lp (fun _ : ℤ ↦ ℝ) p →L[ℝ] lp (fun _ : ℤ ↦ ℝ) p) (x : BourgainMorreySeq p q p) :
    conjByEquivLpSelf hpq hp T x = (equivLpSelf hpq hp).symm (T (equivLpSelf hpq hp x)) := rfl

/-- Evaluation of `(conjByEquivLpSelf).symm`. -/
@[simp, grind =]
theorem conjByEquivLpSelf_symm_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞)
    (S : BourgainMorreySeq p q p →L[ℝ] BourgainMorreySeq p q p) (y : lp (fun _ : ℤ ↦ ℝ) p) :
    (conjByEquivLpSelf hpq hp).symm S y = equivLpSelf hpq hp (S ((equivLpSelf hpq hp).symm y)) :=
  rfl

/-- **Corollary 5.1(3b)**: a linear operator on $\ell^p(\mathbb{Z})$ is bounded (continuous) if
and only if its conjugate on $\ell^p_{q, p}(\mathbb{Z})$ is bounded (continuous). -/
theorem continuous_conj_equivLpSelf_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞)
    (T : lp (fun _ : ℤ ↦ ℝ) p →ₗ[ℝ] lp (fun _ : ℤ ↦ ℝ) p) :
    Continuous T ↔
      Continuous (fun x : BourgainMorreySeq p q p ↦
        (equivLpSelf hpq hp).symm (T (equivLpSelf hpq hp x))) := by
  refine ⟨fun hT ↦ (equivLpSelf hpq hp).symm.continuous.comp
    (hT.comp (equivLpSelf hpq hp).continuous), fun hS ↦ ?_⟩
  have hcomp : (fun y : lp (fun _ : ℤ ↦ ℝ) p ↦
      equivLpSelf hpq hp ((equivLpSelf hpq hp).symm
        (T (equivLpSelf hpq hp ((equivLpSelf hpq hp).symm y))))) = ⇑T := by
    ext y k
    simp
  rw [← hcomp]
  exact (equivLpSelf hpq hp).continuous.comp (hS.comp (equivLpSelf hpq hp).symm.continuous)

end BourgainMorreySeq

end Corollary51

/-! ### Section 3: Corollaries 2.3.1 & 5.2 — Three uncountable families of equivalent norms -/

section ThreeFamilies

/-- Dyadic-family norm on $\ell^p(\mathbb{Z})$ induced by $\ell^p_{q, p}(\mathbb{Z})$:
$\|x\|^{\mathcal{D}}_{\ell^p_{q, p}} = C_{p, q} \|x\|_{\ell^p}$. -/
def lpDyadicFamilyNorm (p q : ℝ≥0∞) (x : lp (fun _ : ℤ ↦ ℝ) p) : ℝ :=
  dyadicSelfConst p q * ‖x‖

/-- Explicit unfolding of `lpDyadicFamilyNorm`. -/
theorem lpDyadicFamilyNorm_def (p q : ℝ≥0∞) (x : lp (fun _ : ℤ ↦ ℝ) p) :
    lpDyadicFamilyNorm p q x = dyadicSelfConst p q * ‖x‖ := rfl

/-- On $\ell^p_{q, p}(\mathbb{Z})$, `lpDyadicFamilyNorm` agrees with the dyadic Bourgain–Morrey
norm `‖x‖`. -/
theorem lpDyadicFamilyNorm_toLp_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q p) :
    lpDyadicFamilyNorm p q (BourgainMorreySeq.toLp x) = ‖x‖ :=
  (BourgainMorreySeq.norm_eq_const_mul_norm_toLp_self hpq hp x).symm

/-- For every $1 \le p < q \le \infty$, `lpDyadicFamilyNorm p q` satisfies all norm axioms on
$\ell^p(\mathbb{Z})$ and is two-sided equivalent to $\|\cdot\|_{\ell^p}$. -/
theorem lpDyadicFamilyNorm_norm_equiv {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞) :
    (∀ x : lp (fun _ : ℤ ↦ ℝ) p, 0 ≤ lpDyadicFamilyNorm p q x) ∧
      (∀ x : lp (fun _ : ℤ ↦ ℝ) p, lpDyadicFamilyNorm p q x = 0 ↔ x = 0) ∧
      (∀ (c : ℝ) (x : lp (fun _ : ℤ ↦ ℝ) p),
        lpDyadicFamilyNorm p q (c • x) = |c| * lpDyadicFamilyNorm p q x) ∧
      (∀ x y : lp (fun _ : ℤ ↦ ℝ) p,
        lpDyadicFamilyNorm p q (x + y) ≤ lpDyadicFamilyNorm p q x + lpDyadicFamilyNorm p q y) ∧
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ x : lp (fun _ : ℤ ↦ ℝ) p,
        c₁ * ‖x‖ ≤ lpDyadicFamilyNorm p q x ∧ lpDyadicFamilyNorm p q x ≤ c₂ * ‖x‖ := by
  have hC : 0 < dyadicSelfConst p q := dyadicSelfConst_pos hpq hp
  refine ⟨fun x ↦ mul_nonneg hC.le (norm_nonneg x), fun x ↦ ?_, fun c x ↦ ?_, fun x y ↦ ?_,
    dyadicSelfConst p q, hC, dyadicSelfConst p q, hC, fun x ↦ ⟨le_rfl, le_rfl⟩⟩
  · rw [lpDyadicFamilyNorm_def, mul_eq_zero, or_iff_right hC.ne', norm_eq_zero]
  · rw [lpDyadicFamilyNorm_def, lpDyadicFamilyNorm_def, norm_smul, Real.norm_eq_abs]; ring
  · rw [lpDyadicFamilyNorm_def, lpDyadicFamilyNorm_def, lpDyadicFamilyNorm_def, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le x y) hC.le

/-- For every $1 \le p < q \le \infty$, the scale-normalized centered functional
$x \mapsto \mathrm{centeredNorm}\, p\, q\, p\, x$ is a genuine equivalent norm on
$\ell^p(\mathbb{Z})$. -/
theorem centeredNorm_lp_norm_equiv {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞) :
    (∀ x : lp (fun _ : ℤ ↦ ℝ) p, 0 ≤ centeredNorm p q p x) ∧
      (∀ x : lp (fun _ : ℤ ↦ ℝ) p, centeredNorm p q p x = 0 ↔ x = 0) ∧
      (∀ (c : ℝ) (x : lp (fun _ : ℤ ↦ ℝ) p),
        centeredNorm p q p (c • x) = |c| * centeredNorm p q p x) ∧
      (∀ x y : lp (fun _ : ℤ ↦ ℝ) p,
        centeredNorm p q p (x + y) ≤ centeredNorm p q p x + centeredNorm p q p y) ∧
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ x : lp (fun _ : ℤ ↦ ℝ) p,
        c₁ * ‖x‖ ≤ centeredNorm p q p x ∧ centeredNorm p q p x ≤ c₂ * ‖x‖ := by
  let e := BourgainMorreySeq.equivLpSelf hpq hp
  have hC : 0 < dyadicSelfConst p q := dyadicSelfConst_pos hpq hp
  obtain ⟨a₁, ha₁, a₂, ha₂, heq⟩ := exists_centeredNorm_equiv p q p hpq.le hp
  refine ⟨fun x ↦ centeredNorm_nonneg p q p x, fun x ↦ ?_, fun c x ↦ ?_, fun x y ↦ ?_,
    a₁ * dyadicSelfConst p q, mul_pos ha₁ hC, a₂ * dyadicSelfConst p q, mul_pos ha₂ hC, fun x ↦ ?_⟩
  · have hcoe : ⇑(e.symm x) = ⇑x := by
      ext k; exact BourgainMorreySeq.equivLpSelf_symm_apply hpq hp x k
    rw [← hcoe, centeredNorm_eq_zero_iff hpq.le hp (e.symm x)]
    exact ⟨fun h ↦ by simpa [h] using (e.apply_symm_apply x).symm, fun h ↦ by simp [h]⟩
  · have hcoe : (⇑(c • x) : ℤ → ℝ) = fun l ↦ c * x l := by ext l; simp [lp.coeFn_smul]
    change centeredNorm p q p (⇑(c • x)) = |c| * centeredNorm p q p (⇑x)
    rw [hcoe]
    exact centeredNorm_smul hp c ⇑x
  · have hcoe : ⇑(e.symm x + e.symm y) = ⇑(x + y) := by
      ext k; simp [e]
    have hcx : ⇑(e.symm x) = ⇑x := by
      ext k; exact BourgainMorreySeq.equivLpSelf_symm_apply hpq hp x k
    have hcy : ⇑(e.symm y) = ⇑y := by
      ext k; exact BourgainMorreySeq.equivLpSelf_symm_apply hpq hp y k
    simpa only [hcoe, hcx, hcy] using centeredNorm_add_le hpq.le hp (e.symm x) (e.symm y)
  · have hcoe : ⇑(e.symm x) = ⇑x := by
      ext k; exact BourgainMorreySeq.equivLpSelf_symm_apply hpq hp x k
    have hnorm : ‖e.symm x‖ = dyadicSelfConst p q * ‖x‖ :=
      BourgainMorreySeq.norm_equivLpSelf_symm hpq hp x
    have h := heq (e.symm x)
    rw [hcoe, hnorm] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- For every $1 \le p < q \le \infty$, the scale-normalized dyadic-length functional
$x \mapsto \mathrm{dyadicLengthNorm}\, p\, q\, p\, x$ is a genuine equivalent norm on
$\ell^p(\mathbb{Z})$. -/
theorem dyadicLengthNorm_lp_norm_equiv {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞) :
    (∀ x : lp (fun _ : ℤ ↦ ℝ) p, 0 ≤ dyadicLengthNorm p q p x) ∧
      (∀ x : lp (fun _ : ℤ ↦ ℝ) p, dyadicLengthNorm p q p x = 0 ↔ x = 0) ∧
      (∀ (c : ℝ) (x : lp (fun _ : ℤ ↦ ℝ) p),
        dyadicLengthNorm p q p (c • x) = |c| * dyadicLengthNorm p q p x) ∧
      (∀ x y : lp (fun _ : ℤ ↦ ℝ) p,
        dyadicLengthNorm p q p (x + y) ≤ dyadicLengthNorm p q p x + dyadicLengthNorm p q p y) ∧
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ x : lp (fun _ : ℤ ↦ ℝ) p,
        c₁ * ‖x‖ ≤ dyadicLengthNorm p q p x ∧ dyadicLengthNorm p q p x ≤ c₂ * ‖x‖ := by
  let e := BourgainMorreySeq.equivLpSelf hpq hp
  have hC : 0 < dyadicSelfConst p q := dyadicSelfConst_pos hpq hp
  obtain ⟨a₁, ha₁, a₂, ha₂, heq⟩ := exists_dyadicLengthNorm_equiv p q p hpq.le hp
  refine ⟨fun x ↦ dyadicLengthNorm_nonneg p q p x, fun x ↦ ?_, fun c x ↦ ?_, fun x y ↦ ?_,
    a₁ * dyadicSelfConst p q, mul_pos ha₁ hC, a₂ * dyadicSelfConst p q, mul_pos ha₂ hC, fun x ↦ ?_⟩
  · have hcoe : ⇑(e.symm x) = ⇑x := by
      ext k; exact BourgainMorreySeq.equivLpSelf_symm_apply hpq hp x k
    rw [← hcoe, dyadicLengthNorm_eq_zero_iff hpq.le hp (e.symm x)]
    exact ⟨fun h ↦ by simpa [h] using (e.apply_symm_apply x).symm, fun h ↦ by simp [h]⟩
  · have hcoe : (⇑(c • x) : ℤ → ℝ) = fun l ↦ c * x l := by ext l; simp [lp.coeFn_smul]
    change dyadicLengthNorm p q p (⇑(c • x)) = |c| * dyadicLengthNorm p q p (⇑x)
    rw [hcoe]
    exact dyadicLengthNorm_smul hp c ⇑x
  · have hcoe : ⇑(e.symm x + e.symm y) = ⇑(x + y) := by
      ext k; simp [e]
    have hcx : ⇑(e.symm x) = ⇑x := by
      ext k; exact BourgainMorreySeq.equivLpSelf_symm_apply hpq hp x k
    have hcy : ⇑(e.symm y) = ⇑y := by
      ext k; exact BourgainMorreySeq.equivLpSelf_symm_apply hpq hp y k
    simpa only [hcoe, hcx, hcy] using dyadicLengthNorm_add_le hpq.le hp (e.symm x) (e.symm y)
  · have hcoe : ⇑(e.symm x) = ⇑x := by
      ext k; exact BourgainMorreySeq.equivLpSelf_symm_apply hpq hp x k
    have hnorm : ‖e.symm x‖ = dyadicSelfConst p q * ‖x‖ :=
      BourgainMorreySeq.norm_equivLpSelf_symm hpq hp x
    have h := heq (e.symm x)
    rw [hcoe, hnorm] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem sum_centeredInterval_single_zero_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (m : ℤ) (R : ℕ) :
    (∑ l ∈ centeredInterval m R,
        |((lp.single p (0 : ℤ) (1 : ℝ) : lp (fun _ : ℤ ↦ ℝ) p) l)| ^ p.toReal) =
      if m ∈ centeredInterval 0 R then 1 else 0 := by
  have hp_pos : 0 < p.toReal := p_toReal_pos hp
  by_cases hm : m ∈ centeredInterval 0 R
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
    have h0 : (0 : ℤ) ∈ centeredInterval m R := mem_centeredInterval_comm.mpr hm
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp [lp.single_apply]
    · intro l _ hl
      simp [lp.single_apply, hl, Real.zero_rpow hp_pos.ne']
    · intro hnot; exact absurd h0 hnot
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl0 : l ≠ 0 := by
      intro h
      subst h
      exact hm (mem_centeredInterval_comm.mp hl)
    simp [lp.single_apply, hl0, Real.zero_rpow hp_pos.ne']

private theorem tsum_ennreal_ofReal_mul_ite_centered (R : ℕ) {w : ℝ} :
    (∑' m : ℤ, ENNReal.ofReal (w * if m ∈ centeredInterval 0 R then 1 else 0)) =
      ENNReal.ofReal (((2 * R + 1 : ℕ) : ℝ) * w) := by
  rw [tsum_eq_sum (s := centeredInterval 0 R)]
  · calc ∑ m ∈ centeredInterval 0 R,
          ENNReal.ofReal (w * if m ∈ centeredInterval 0 R then 1 else 0)
        = ∑ _m ∈ centeredInterval 0 R, ENNReal.ofReal w :=
          Finset.sum_congr rfl fun m hm ↦ by simp [hm]
      _ = ((centeredInterval 0 R).card : ℝ≥0∞) * ENNReal.ofReal w := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (((2 * R + 1 : ℕ) : ℝ) * w) := by
          rw [card_centeredInterval, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  · intro m hm
    simp [hm]

private theorem summable_and_toReal_of_tsum_ofReal_lt_top {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hfin : (∑' n : ℕ, ENNReal.ofReal (f n)) ≠ ∞) :
    Summable f ∧ (∑' n : ℕ, ENNReal.ofReal (f n)).toReal = ∑' n : ℕ, f n := by
  have hnn : Summable fun n : ℕ ↦ (ENNReal.ofReal (f n)).toNNReal :=
    ENNReal.summable_toNNReal_of_tsum_ne_top hfin
  have hreal : Summable f := by
    refine (NNReal.summable_coe.mpr hnn).congr fun n ↦ ?_
    change (ENNReal.ofReal (f n)).toReal = f n
    exact ENNReal.toReal_ofReal (hf n)
  refine ⟨hreal, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hreal, ENNReal.toReal_ofReal (tsum_nonneg hf)]

/-- Evaluation of `lpDyadicFamilyNorm` on `lp.single p 0 1`. -/
theorem lpDyadicFamilyNorm_single_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)] :
    lpDyadicFamilyNorm p q (lp.single p (0 : ℤ) (1 : ℝ)) = dyadicSelfConst p q := by
  rw [lpDyadicFamilyNorm_def, lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)),
    norm_one, mul_one]

/-- Evaluation of `centeredNorm p q p` on `lp.single p 0 1` as a convergent series in $N$. -/
theorem centeredNorm_self_single_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hp : p ≠ ∞) :
    Summable (fun N : ℕ ↦ ((2 * N + 1 : ℕ) : ℝ) ^ (p.toReal / q.toReal - 2)) ∧
      centeredNorm p q p (lp.single p (0 : ℤ) (1 : ℝ)) =
        (∑' N : ℕ, ((2 * N + 1 : ℕ) : ℝ) ^ (p.toReal / q.toReal - 2)) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := p_toReal_pos hp
  let e0 : lp (fun _ : ℤ ↦ ℝ) p := lp.single p (0 : ℤ) (1 : ℝ)
  have hmem : MemBourgainMorrey p q p ⇑e0 :=
    (memBourgainMorrey_self_iff hpq hp _).mpr (lp.memℓp _)
  have hfin : centeredENorm p q p ⇑e0 < ∞ :=
    (memBourgainMorrey_iff_centeredENorm_lt_top hpq.le hp _).mp hmem
  have hE : centeredENorm p q p ⇑e0 =
      (∑' N : ℕ, ENNReal.ofReal (((2 * N + 1 : ℕ) : ℝ) ^ (p.toReal / q.toReal - 2))) ^
        (1 / p.toReal) := by
    rw [centeredENorm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp), tsum_prod']
    congr 1
    refine tsum_congr fun N ↦ ?_
    have hinner : ∀ m : ℤ,
        ENNReal.ofReal
            (((2 * N + 1 : ℕ) : ℝ) ^ (p.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
              (∑ l ∈ centeredInterval m N, |e0 l| ^ p.toReal) ^ (p.toReal / p.toReal)) =
          ENNReal.ofReal
            (((2 * N + 1 : ℕ) : ℝ) ^ (p.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
              if m ∈ centeredInterval 0 N then 1 else 0) := by
      intro m
      rw [sum_centeredInterval_single_zero_rpow hp m N, div_self hp_pos.ne', Real.rpow_one]
    simp_rw [hinner]
    rw [tsum_ennreal_ofReal_mul_ite_centered N]
    congr 1
    have hpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
    conv_lhs => lhs; rw [← Real.rpow_one ((2 * N + 1 : ℕ) : ℝ)]
    rw [← Real.rpow_add hpos, ← p_div_q_sub_one_eq hp q]
    congr 1; ring
  have htsum_ne_top :
      (∑' N : ℕ, ENNReal.ofReal (((2 * N + 1 : ℕ) : ℝ) ^ (p.toReal / q.toReal - 2))) ≠ ∞ := by
    intro htop
    rw [hE, htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hfin
    exact lt_irrefl ∞ hfin
  obtain ⟨hsum, htoReal⟩ :=
    summable_and_toReal_of_tsum_ofReal_lt_top (fun N ↦ by positivity) htsum_ne_top
  refine ⟨hsum, ?_⟩
  change (centeredENorm p q p ⇑e0).toReal = _
  rw [hE, ← htoReal, ← ENNReal.toReal_rpow]

/-- Evaluation of `dyadicLengthNorm p q p` on `lp.single p 0 1` as a convergent series in $N$. -/
theorem dyadicLengthNorm_self_single_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpq : p < q) (hp : p ≠ ∞) :
    Summable (fun N : ℕ ↦ ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (p.toReal / q.toReal - 1)) ∧
      dyadicLengthNorm p q p (lp.single p (0 : ℤ) (1 : ℝ)) =
        (∑' N : ℕ, ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (p.toReal / q.toReal - 1)) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := p_toReal_pos hp
  let e0 : lp (fun _ : ℤ ↦ ℝ) p := lp.single p (0 : ℤ) (1 : ℝ)
  have hmem : MemBourgainMorrey p q p ⇑e0 :=
    (memBourgainMorrey_self_iff hpq hp _).mpr (lp.memℓp _)
  have hfin : dyadicLengthENorm p q p ⇑e0 < ∞ :=
    (memBourgainMorrey_iff_dyadicLengthENorm_lt_top hpq.le hp _).mp hmem
  have hE : dyadicLengthENorm p q p ⇑e0 =
      (∑' N : ℕ, ENNReal.ofReal (((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (p.toReal / q.toReal - 1))) ^
        (1 / p.toReal) := by
    rw [dyadicLengthENorm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp), tsum_prod']
    congr 1
    refine tsum_congr fun N ↦ ?_
    have hinner : ∀ m : ℤ,
        ENNReal.ofReal
            (((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (p.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
              (∑ l ∈ centeredInterval m (2 ^ N), |e0 l| ^ p.toReal) ^ (p.toReal / p.toReal)) =
          ENNReal.ofReal
            (((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (p.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
              if m ∈ centeredInterval 0 (2 ^ N) then 1 else 0) := by
      intro m
      rw [sum_centeredInterval_single_zero_rpow hp m (2 ^ N), div_self hp_pos.ne', Real.rpow_one]
    simp_rw [hinner]
    rw [tsum_ennreal_ofReal_mul_ite_centered (2 ^ N)]
    congr 1
    have hcard : (2 * 2 ^ N + 1 : ℕ) = 2 ^ (N + 1) + 1 := by ring
    rw [hcard]
    have hpos : (0 : ℝ) < ((2 ^ (N + 1) + 1 : ℕ) : ℝ) := by positivity
    conv_lhs => lhs; rw [← Real.rpow_one ((2 ^ (N + 1) + 1 : ℕ) : ℝ)]
    rw [← Real.rpow_add hpos, ← p_div_q_sub_one_eq hp q]
    congr 1; ring
  have htsum_ne_top :
      (∑' N : ℕ, ENNReal.ofReal (((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (p.toReal / q.toReal - 1))) ≠ ∞ := by
    intro htop
    rw [hE, htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hfin
    exact lt_irrefl ∞ hfin
  obtain ⟨hsum, htoReal⟩ :=
    summable_and_toReal_of_tsum_ofReal_lt_top (fun N ↦ by positivity) htsum_ne_top
  refine ⟨hsum, ?_⟩
  change (dyadicLengthENorm p q p ⇑e0).toReal = _
  rw [hE, ← htoReal, ← ENNReal.toReal_rpow]

private theorem p_lt_ofReal_of_mem_Ioi {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {q : ℝ} (hq : q ∈ Set.Ioi p.toReal) : p < ENNReal.ofReal q := by
  have hp_pos : 0 < p.toReal := p_toReal_pos hp
  rw [← ENNReal.ofReal_toReal hp]
  exact ENNReal.ofReal_lt_ofReal_iff (hp_pos.trans hq) |>.mpr hq

/-- Strict anti-monotonicity in $q \in (p, \infty)$ of the centered norm evaluated at $e^0$. -/
theorem strictAntiOn_centeredNorm_single {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    StrictAntiOn
      (fun q : ℝ ↦ centeredNorm p (ENNReal.ofReal q) p (lp.single p (0 : ℤ) (1 : ℝ)))
      (Set.Ioi p.toReal) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hp_pos : 0 < p.toReal := p_toReal_pos hp
  have hq₁_pos : 0 < q₁ := hp_pos.trans hq₁
  have hq₂_pos : 0 < q₂ := hq₁_pos.trans hlt
  obtain ⟨hsum₁, heq₁⟩ := centeredNorm_self_single_zero (p_lt_ofReal_of_mem_Ioi hp hq₁) hp
  obtain ⟨hsum₂, heq₂⟩ := centeredNorm_self_single_zero (p_lt_ofReal_of_mem_Ioi hp hq₂) hp
  rw [ENNReal.toReal_ofReal hq₁_pos.le] at hsum₁ heq₁
  rw [ENNReal.toReal_ofReal hq₂_pos.le] at hsum₂ heq₂
  dsimp only
  rw [heq₁, heq₂]
  have hdiv : p.toReal / q₂ < p.toReal / q₁ := div_lt_div_of_pos_left hp_pos hq₁_pos hlt
  have hle : ∀ N : ℕ, ((2 * N + 1 : ℕ) : ℝ) ^ (p.toReal / q₂ - 2) ≤
      ((2 * N + 1 : ℕ) : ℝ) ^ (p.toReal / q₁ - 2) := fun N ↦ by
    refine Real.rpow_le_rpow_of_exponent_le ?_ (by linarith)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hlt1 : ((2 * 1 + 1 : ℕ) : ℝ) ^ (p.toReal / q₂ - 2) <
      ((2 * 1 + 1 : ℕ) : ℝ) ^ (p.toReal / q₁ - 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have htsum_lt :
      (∑' N : ℕ, ((2 * N + 1 : ℕ) : ℝ) ^ (p.toReal / q₂ - 2)) <
        (∑' N : ℕ, ((2 * N + 1 : ℕ) : ℝ) ^ (p.toReal / q₁ - 2)) :=
    Summable.tsum_lt_tsum (i := 1) hle hlt1 hsum₂ hsum₁
  exact Real.rpow_lt_rpow (tsum_nonneg fun N ↦ by positivity) htsum_lt (one_div_pos.mpr hp_pos)

/-- Strict anti-monotonicity in $q \in (p, \infty)$ of the dyadic-length norm evaluated at $e^0$. -/
theorem strictAntiOn_dyadicLengthNorm_single {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    StrictAntiOn
      (fun q : ℝ ↦ dyadicLengthNorm p (ENNReal.ofReal q) p (lp.single p (0 : ℤ) (1 : ℝ)))
      (Set.Ioi p.toReal) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hp_pos : 0 < p.toReal := p_toReal_pos hp
  have hq₁_pos : 0 < q₁ := hp_pos.trans hq₁
  have hq₂_pos : 0 < q₂ := hq₁_pos.trans hlt
  obtain ⟨hsum₁, heq₁⟩ := dyadicLengthNorm_self_single_zero (p_lt_ofReal_of_mem_Ioi hp hq₁) hp
  obtain ⟨hsum₂, heq₂⟩ := dyadicLengthNorm_self_single_zero (p_lt_ofReal_of_mem_Ioi hp hq₂) hp
  rw [ENNReal.toReal_ofReal hq₁_pos.le] at hsum₁ heq₁
  rw [ENNReal.toReal_ofReal hq₂_pos.le] at hsum₂ heq₂
  dsimp only
  rw [heq₁, heq₂]
  have hdiv : p.toReal / q₂ < p.toReal / q₁ := div_lt_div_of_pos_left hp_pos hq₁_pos hlt
  have hle : ∀ N : ℕ, ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (p.toReal / q₂ - 1) ≤
      ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (p.toReal / q₁ - 1) := fun N ↦ by
    refine Real.rpow_le_rpow_of_exponent_le ?_ (by linarith)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hlt0 : ((2 ^ (0 + 1) + 1 : ℕ) : ℝ) ^ (p.toReal / q₂ - 1) <
      ((2 ^ (0 + 1) + 1 : ℕ) : ℝ) ^ (p.toReal / q₁ - 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have htsum_lt :
      (∑' N : ℕ, ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (p.toReal / q₂ - 1)) <
        (∑' N : ℕ, ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (p.toReal / q₁ - 1)) :=
    Summable.tsum_lt_tsum (i := 0) hle hlt0 hsum₂ hsum₁
  exact Real.rpow_lt_rpow (tsum_nonneg fun N ↦ by positivity) htsum_lt (one_div_pos.mpr hp_pos)

/-- **Corollary 5.2(b)**: as $q$ ranges over $(p, \infty)$, the dyadic-family norms
$\|\cdot\|^{\mathcal{D}}_{\ell^p_{q, p}}$ form an uncountable family of pairwise distinct
equivalent norms on $\ell^p(\mathbb{Z})$. -/
theorem uncountable_dyadicFamilyNorms {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ¬ (Set.range fun q : Set.Ioi p.toReal ↦
      lpDyadicFamilyNorm p (ENNReal.ofReal q.1)).Countable := by
  refine uncountable_range_Ioi p.toReal
    (f := fun q : ℝ ↦ lpDyadicFamilyNorm p (ENNReal.ofReal q))
    fun q₁ hq₁ q₂ hq₂ hfun ↦ ?_
  have heval : dyadicSelfConst p (ENNReal.ofReal q₁) = dyadicSelfConst p (ENNReal.ofReal q₂) := by
    have h := congr_fun hfun (lp.single p (0 : ℤ) (1 : ℝ))
    simpa only [lpDyadicFamilyNorm_single_zero] using h
  exact (strictAntiOn_dyadicSelfConst hp).injOn hq₁ hq₂ heval

/-- **Corollaries 2.3.1 & 5.2(a)**: as $q$ ranges over $(p, \infty)$, the scale-normalized
centered-family norms form an uncountable family of pairwise distinct equivalent norms on
$\ell^p(\mathbb{Z})$. -/
theorem uncountable_centeredFamilyNorms {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ¬ (Set.range fun q : Set.Ioi p.toReal ↦
      fun x : lp (fun _ : ℤ ↦ ℝ) p ↦ centeredNorm p (ENNReal.ofReal q.1) p x).Countable := by
  refine uncountable_range_Ioi p.toReal
    (f := fun q : ℝ ↦ fun x : lp (fun _ : ℤ ↦ ℝ) p ↦ centeredNorm p (ENNReal.ofReal q) p x)
    fun q₁ hq₁ q₂ hq₂ hfun ↦ ?_
  exact (strictAntiOn_centeredNorm_single hp).injOn hq₁ hq₂
    (congr_fun hfun (lp.single p (0 : ℤ) (1 : ℝ)))

/-- **Corollary 5.2(c)**: as $q$ ranges over $(p, \infty)$, the scale-normalized
dyadic-length-family norms form an uncountable family of pairwise distinct equivalent norms on
$\ell^p(\mathbb{Z})$. -/
theorem uncountable_dyadicLengthFamilyNorms {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ¬ (Set.range fun q : Set.Ioi p.toReal ↦
      fun x : lp (fun _ : ℤ ↦ ℝ) p ↦ dyadicLengthNorm p (ENNReal.ofReal q.1) p x).Countable := by
  refine uncountable_range_Ioi p.toReal
    (f := fun q : ℝ ↦ fun x : lp (fun _ : ℤ ↦ ℝ) p ↦ dyadicLengthNorm p (ENNReal.ofReal q) p x)
    fun q₁ hq₁ q₂ hq₂ hfun ↦ ?_
  exact (strictAntiOn_dyadicLengthNorm_single hp).injOn hq₁ hq₂
    (congr_fun hfun (lp.single p (0 : ℤ) (1 : ℝ)))

/-- Specialization of the unnormalized centered-norm divergence to $r = p$: for
$1 \le p < q < \infty$, the literal unnormalized centered expression equals $\infty$ for every
nonzero $x \in \ell^p(\mathbb{Z})$. -/
theorem centeredENormRaw_eq_top_of_self {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpq : p < q) (hq : q ≠ ∞) {x : lp (fun _ : ℤ ↦ ℝ) p} (hx : x ≠ 0) :
    centeredENormRaw p q p ⇑x = ∞ := by
  have hp : p ≠ ∞ := hpq.ne_top
  have hsub : p.toReal * (p⁻¹.toReal - q⁻¹.toReal) ≤ 2 := by
    have heq : p.toReal * (p⁻¹.toReal - q⁻¹.toReal) = 1 - p.toReal / q.toReal := by
      linarith [p_div_q_sub_one_eq hp q]
    rw [heq]
    have hnn : 0 ≤ p.toReal / q.toReal := by positivity
    linarith
  have hx_ne : (⇑x : ℤ → ℝ) ≠ 0 := fun h ↦ hx (by ext k; exact congr_fun h k)
  exact centeredENormRaw_eq_top_of_ne_zero hpq hq hp hsub hx_ne

/-- Specialization of the unnormalized dyadic-length-norm divergence to $r = p$: for
$1 \le p < q < \infty$, the literal unnormalized dyadic-length expression equals $\infty$ for every
nonzero $x \in \ell^p(\mathbb{Z})$. -/
theorem dyadicLengthENormRaw_eq_top_of_self {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpq : p < q) (hq : q ≠ ∞) {x : lp (fun _ : ℤ ↦ ℝ) p} (hx : x ≠ 0) :
    dyadicLengthENormRaw p q p ⇑x = ∞ := by
  have hp : p ≠ ∞ := hpq.ne_top
  have hsub : p.toReal * (p⁻¹.toReal - q⁻¹.toReal) ≤ 1 := by
    have heq : p.toReal * (p⁻¹.toReal - q⁻¹.toReal) = 1 - p.toReal / q.toReal := by
      linarith [p_div_q_sub_one_eq hp q]
    rw [heq]
    have hnn : 0 ≤ p.toReal / q.toReal := by positivity
    linarith
  have hx_ne : (⇑x : ℤ → ℝ) ≠ 0 := fun h ↦ hx (by ext k; exact congr_fun h k)
  exact dyadicLengthENormRaw_eq_top_of_ne_zero hpq hq hp hsub hx_ne

end ThreeFamilies

/-! ### Section 4: Remark 5.4 — The Hilbertian case $p = r = 2$ -/

section HilbertianCase

namespace BourgainMorreySeq

/-- **Remark 5.4**: for $2 < q \le \infty$, the dyadic norm on $\ell^2_{q, 2}(\mathbb{Z})$
satisfies the parallelogram law, reflecting its Hilbertian structure inherited from
$\ell^2(\mathbb{Z})$. -/
theorem parallelogram_law_two {q : ℝ≥0∞} (hq : (2 : ℝ≥0∞) < q)
    (x y : BourgainMorreySeq 2 q 2) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hadd : ‖x + y‖ = dyadicSelfConst 2 q * ‖toLp x + toLp y‖ := by
    simpa only [map_add] using norm_eq_const_mul_norm_toLp_self hq h2 (x + y)
  have hsub : ‖x - y‖ = dyadicSelfConst 2 q * ‖toLp x - toLp y‖ := by
    simpa only [map_sub] using norm_eq_const_mul_norm_toLp_self hq h2 (x - y)
  have hx : ‖x‖ = dyadicSelfConst 2 q * ‖toLp x‖ := norm_eq_const_mul_norm_toLp_self hq h2 x
  have hy : ‖y‖ = dyadicSelfConst 2 q * ‖toLp y‖ := norm_eq_const_mul_norm_toLp_self hq h2 y
  have hpar : ‖toLp x + toLp y‖ ^ 2 + ‖toLp x - toLp y‖ ^ 2 =
      2 * (‖toLp x‖ ^ 2 + ‖toLp y‖ ^ 2) :=
    parallelogram_law_with_norm (𝕜 := ℝ) (toLp x) (toLp y)
  rw [hadd, hsub, hx, hy]
  calc (dyadicSelfConst 2 q * ‖toLp x + toLp y‖) ^ 2 +
        (dyadicSelfConst 2 q * ‖toLp x - toLp y‖) ^ 2
      = (dyadicSelfConst 2 q) ^ 2 * (‖toLp x + toLp y‖ ^ 2 + ‖toLp x - toLp y‖ ^ 2) := by ring
    _ = (dyadicSelfConst 2 q) ^ 2 * (2 * (‖toLp x‖ ^ 2 + ‖toLp y‖ ^ 2)) := by rw [hpar]
    _ = 2 * (dyadicSelfConst 2 q * ‖toLp x‖) ^ 2 + 2 * (dyadicSelfConst 2 q * ‖toLp y‖) ^ 2 := by
        ring

end BourgainMorreySeq

end HilbertianCase

/-! ### Section 5: Proposition 5.5 & Remark 5.6 — The boundary case $q = \infty$ -/

section QInftyCase

/-- Upper norm-equivalence constant for $\ell^p_{\infty, r}(\mathbb{Z}) = \ell^r(\mathbb{Z})$:
$2^{1/r}$ when $p \le r$ and $(1 - 2^{-r/p})^{-1/r}$ when $r < p$. -/
def qInftyConst (p r : ℝ≥0∞) : ℝ :=
  if p ≤ r then (2 : ℝ) ^ (1 / r.toReal)
  else (1 - (2 : ℝ) ^ (-r.toReal / p.toReal)) ^ (-1 / r.toReal)

/-- Explicit unfolding of `qInftyConst`. -/
theorem qInftyConst_def (p r : ℝ≥0∞) :
    qInftyConst p r =
      if p ≤ r then (2 : ℝ) ^ (1 / r.toReal)
      else (1 - (2 : ℝ) ^ (-r.toReal / p.toReal)) ^ (-1 / r.toReal) := rfl

/-- Positivity of `qInftyConst p r` for $1 \le p < \infty$ and $1 \le r < \infty$. -/
theorem qInftyConst_pos {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp : p ≠ ∞) (hr : r ≠ ∞) :
    0 < qInftyConst p r := by
  rw [qInftyConst_def]
  split_ifs
  · positivity
  · have hneg : -r.toReal / p.toReal < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (p_toReal_pos hr)) (p_toReal_pos hp)
    have hlt : (2 : ℝ) ^ (-r.toReal / p.toReal) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hneg
    exact Real.rpow_pos_of_pos (sub_pos.mpr hlt) _

private theorem norm_dyadicSlice_qInfty_rpow_le_of_le {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (hr : r ≠ ∞) (hpr : p ≤ r) (x : ℤ → ℝ) (jk : ℕ × ℤ) :
    ‖dyadicSlice p ∞ x jk‖ ^ r.toReal ≤
      ((2 : ℝ)⁻¹) ^ jk.1 * ∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ r.toReal := by
  have hp_pos : 0 < p.toReal := p_toReal_pos hp
  have hr_pos : 0 < r.toReal := p_toReal_pos hr
  have hle_real : p.toReal ≤ r.toReal := ENNReal.toReal_mono hr hpr
  have hdiv_ge : 1 ≤ r.toReal / p.toReal := (one_le_div hp_pos).mpr hle_real
  have hcard : ((dyadicInterval jk.1 jk.2).card : ℝ) = (2 : ℝ) ^ jk.1 := by
    rw [card_dyadicInterval]; norm_cast
  have hcard_pos : (0 : ℝ) < (2 : ℝ) ^ jk.1 := by positivity
  rw [norm_dyadicSlice_rpow_eq hp x jk, hcard]
  have hexp : r.toReal * ((∞ : ℝ≥0∞)⁻¹.toReal - p⁻¹.toReal) = -r.toReal / p.toReal := by
    rw [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.toReal_inv, zero_sub]
    ring
  rw [hexp]
  have hjensen := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := dyadicInterval jk.1 jk.2)
    (f := fun l ↦ |x l| ^ p.toReal) hdiv_ge (fun l _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  rw [hcard] at hjensen
  have hsum_eq :
      (∑ l ∈ dyadicInterval jk.1 jk.2, (|x l| ^ p.toReal) ^ (r.toReal / p.toReal)) =
        ∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ r.toReal :=
    Finset.sum_congr rfl fun l _ ↦ by
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp_pos.ne']
  rw [hsum_eq] at hjensen
  calc ((2 : ℝ) ^ jk.1) ^ (-r.toReal / p.toReal) *
        (∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ p.toReal) ^ (r.toReal / p.toReal)
      ≤ ((2 : ℝ) ^ jk.1) ^ (-r.toReal / p.toReal) *
        (((2 : ℝ) ^ jk.1) ^ (r.toReal / p.toReal - 1) *
          ∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ r.toReal) :=
        mul_le_mul_of_nonneg_left hjensen (by positivity)
    _ = (((2 : ℝ) ^ jk.1) ^ (-r.toReal / p.toReal) *
          ((2 : ℝ) ^ jk.1) ^ (r.toReal / p.toReal - 1)) *
          ∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ r.toReal := by ring
    _ = ((2 : ℝ)⁻¹) ^ jk.1 * ∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ r.toReal := by
        rw [← Real.rpow_add hcard_pos]
        have hexp_add : -r.toReal / p.toReal + (r.toReal / p.toReal - 1) = -1 := by ring
        rw [hexp_add, Real.rpow_neg_one, inv_pow]

/-- **Proposition 5.5 (Set equality)**: for $1 \le p < \infty$ and $1 \le r < \infty$,
$\ell^p_{\infty, r}(\mathbb{Z})$ coincides with $\ell^r(\mathbb{Z})$ as a set. -/
theorem memBourgainMorrey_qInfty_iff {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (hr : r ≠ ∞) (x : ℤ → ℝ) :
    MemBourgainMorrey p ∞ r x ↔ Memℓp x r := by
  by_cases hpr : p ≤ r
  · refine ⟨fun hx ↦ memℓp_of_memBourgainMorrey hx, fun hx ↦ ?_⟩
    have hr_pos : 0 < r.toReal := p_toReal_pos hr
    have hxsum : Summable fun l : ℤ ↦ |x l| ^ r.toReal := by
      simpa [Real.norm_eq_abs] using hx.summable hr_pos
    let f : ℕ × ℤ → ℝ := fun jk ↦ ‖dyadicSlice p ∞ x jk‖ ^ r.toReal
    have hf_nn : ∀ jk, 0 ≤ f jk := fun jk ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hk_sum : ∀ j : ℕ, Summable fun k : ℤ ↦ ∑ l ∈ dyadicInterval j k, |x l| ^ r.toReal :=
      fun j ↦ (summable_sum_dyadicInterval_iff (fun l ↦ Real.rpow_nonneg (abs_nonneg _) _) j).mpr
        hxsum
    have hk_summable : ∀ j : ℕ, Summable fun k : ℤ ↦ f (j, k) := fun j ↦
      Summable.of_nonneg_of_le (fun k ↦ hf_nn (j, k))
        (fun k ↦ norm_dyadicSlice_qInfty_rpow_le_of_le hp hr hpr x (j, k))
        ((hk_sum j).mul_left (((2 : ℝ)⁻¹) ^ j))
    let M : ℝ := ∑' l : ℤ, |x l| ^ r.toReal
    have hrow : ∀ j : ℕ, (∑' k : ℤ, f (j, k)) ≤ ((2 : ℝ)⁻¹) ^ j * M := by
      intro j
      have h1 := Summable.tsum_le_tsum
        (fun k ↦ norm_dyadicSlice_qInfty_rpow_le_of_le hp hr hpr x (j, k))
        (hk_summable j) ((hk_sum j).mul_left (((2 : ℝ)⁻¹) ^ j))
      dsimp only at h1
      rw [tsum_mul_left,
        tsum_sum_dyadicInterval (fun l ↦ Real.rpow_nonneg (abs_nonneg _) _) j] at h1
      exact h1
    have hgeom2 : Summable fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ j := by
      simpa only [one_div] using summable_geometric_two
    have houter : Summable fun j : ℕ ↦ ∑' k : ℤ, f (j, k) :=
      Summable.of_nonneg_of_le (fun j ↦ tsum_nonneg fun k ↦ hf_nn (j, k)) hrow (hgeom2.mul_right M)
    have hprod : Summable f := (summable_prod_of_nonneg hf_nn).mpr ⟨hk_summable, houter⟩
    exact (memBourgainMorrey_def p ∞ r x).mpr ((memℓp_gen_iff hr_pos).mpr hprod)
  · exact memBourgainMorrey_iff_memℓp_of_le (le_of_not_ge hpr) hp.lt_top hr

namespace BourgainMorreySeq

/-- **Proposition 5.5 (Two-sided norm bounds)**: for $1 \le p < \infty$, $1 \le r < \infty$, and
every $x \in \ell^p_{\infty, r}(\mathbb{Z})$,
$\|x\|_{\ell^r} \le \|x\|_{\ell^p_{\infty, r}} \le C_{p, r} \|x\|_{\ell^r}$. -/
theorem norm_qInfty_bounds {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (hr : r ≠ ∞) (x : BourgainMorreySeq p ∞ r) :
    ‖BourgainMorreySeq.toLp x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ qInftyConst p r * ‖BourgainMorreySeq.toLp x‖ := by
  refine ⟨norm_toLp_apply_le x, ?_⟩
  rw [qInftyConst_def]
  split_ifs with hpr
  · have hr_pos : 0 < r.toReal := p_toReal_pos hr
    let M : ℝ := ‖toLp x‖ ^ r.toReal
    have hxsum : Summable fun l : ℤ ↦ |x l| ^ r.toReal := by
      simpa [Real.norm_eq_abs] using (lp.memℓp (toLp x)).summable hr_pos
    have hrpow_x : (∑' l : ℤ, |x l| ^ r.toReal) = M := by
      dsimp only [M]
      rw [lp.norm_rpow_eq_tsum hr_pos]
      exact tsum_congr fun l ↦ by simp [Real.norm_eq_abs]
    let f : ℕ × ℤ → ℝ := fun jk ↦ ‖dyadicSlice p ∞ ⇑x jk‖ ^ r.toReal
    have hsum_all : Summable f := (lp.memℓp (toDyadicLp x)).summable hr_pos
    have hgeom2 : Summable fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ j := by
      simpa only [one_div] using summable_geometric_two
    have htsum2 : (∑' j : ℕ, ((2 : ℝ)⁻¹) ^ j) = 2 := by
      simpa only [one_div] using tsum_geometric_two
    have htsum_bound : ∑' jk : ℕ × ℤ, f jk ≤ 2 * M := by
      rw [hsum_all.tsum_prod' fun j ↦ hsum_all.prod_factor j]
      have hj_le : ∀ j : ℕ, (∑' k : ℤ, f (j, k)) ≤ ((2 : ℝ)⁻¹) ^ j * M := by
        intro j
        have hk_sum : Summable fun k : ℤ ↦ ∑ l ∈ dyadicInterval j k, |x l| ^ r.toReal :=
          (summable_sum_dyadicInterval_iff (fun l ↦ Real.rpow_nonneg (abs_nonneg _) _) j).mpr hxsum
        calc ∑' k : ℤ, f (j, k)
            ≤ ∑' k : ℤ, ((2 : ℝ)⁻¹) ^ j * ∑ l ∈ dyadicInterval j k, |x l| ^ r.toReal :=
              Summable.tsum_le_tsum
                (fun k ↦ norm_dyadicSlice_qInfty_rpow_le_of_le hp hr hpr ⇑x (j, k))
                (hsum_all.prod_factor j) (hk_sum.mul_left _)
          _ = ((2 : ℝ)⁻¹) ^ j * M := by
              rw [tsum_mul_left,
                tsum_sum_dyadicInterval (fun l ↦ Real.rpow_nonneg (abs_nonneg _) _) j, hrpow_x]
      calc ∑' j : ℕ, ∑' k : ℤ, f (j, k)
          ≤ ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ j * M :=
            Summable.tsum_le_tsum hj_le hsum_all.prod (hgeom2.mul_right M)
        _ = 2 * M := by
            rw [tsum_mul_right, htsum2]
    have hC : 0 ≤ (2 : ℝ) ^ (1 / r.toReal) * ‖toLp x‖ := by positivity
    rw [← Real.rpow_le_rpow_iff (norm_nonneg x) hC hr_pos, ← norm_toDyadicLp x,
      lp.norm_rpow_eq_tsum hr_pos]
    change ∑' jk : ℕ × ℤ, f jk ≤ _
    refine htsum_bound.trans_eq ?_
    dsimp only [M]
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  · have h := norm_le_const_mul_norm_toLp_of_le (le_of_not_ge hpr) hp.lt_top hr x
    have hexp : r.toReal * ((∞ : ℝ≥0∞)⁻¹.toReal - p⁻¹.toReal) = -r.toReal / p.toReal := by
      rw [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.toReal_inv, zero_sub]
      ring
    rwa [hexp] at h

/-- **Proposition 5.5 (Banach-space isomorphism)**: canonical continuous linear equivalence
$\ell^p_{\infty, r}(\mathbb{Z}) \simeq_L \ell^r(\mathbb{Z})$ for $1 \le p < \infty$ and
$1 \le r < \infty$. -/
def equivLpOfQInfty {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp : p ≠ ∞) (hr : r ≠ ∞) :
    BourgainMorreySeq p ∞ r ≃L[ℝ] lp (fun _ : ℤ ↦ ℝ) r :=
  let ofLpQ : lp (fun _ : ℤ ↦ ℝ) r →L[ℝ] BourgainMorreySeq p ∞ r :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ ⟨⇑y, (memBourgainMorrey_qInfty_iff hp hr ⇑y).mpr (lp.memℓp y)⟩
        map_add' := fun _ _ ↦ by ext k; rfl
        map_smul' := fun _ _ ↦ by ext k; rfl }
      (qInftyConst p r)
      (fun y ↦ by
        let x : BourgainMorreySeq p ∞ r :=
          ⟨⇑y, (memBourgainMorrey_qInfty_iff hp hr ⇑y).mpr (lp.memℓp y)⟩
        have hto : toLp x = y := by ext k; rfl
        have hb := (norm_qInfty_bounds hp hr x).2
        rw [hto] at hb
        exact hb)
  ContinuousLinearEquiv.equivOfInverse
    (toLp (p := p) (q := ∞) (r := r))
    ofLpQ
    (fun x ↦ by ext k; rfl)
    (fun y ↦ by ext k; rfl)

/-- Coordinate evaluation of `equivLpOfQInfty`. -/
@[simp, grind =]
theorem equivLpOfQInfty_apply {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (hr : r ≠ ∞) (x : BourgainMorreySeq p ∞ r) (k : ℤ) :
    equivLpOfQInfty hp hr x k = x k := rfl

/-- Coordinate evaluation of `(equivLpOfQInfty).symm`. -/
@[simp, grind =]
theorem equivLpOfQInfty_symm_apply {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (hr : r ≠ ∞) (y : lp (fun _ : ℤ ↦ ℝ) r) (k : ℤ) :
    (equivLpOfQInfty hp hr).symm y k = y k := rfl

/-- **Remark 5.6 (Dual space at $q = \infty$)**: for $1 \le p < \infty$ and $1 \le r < \infty$ with
Hölder conjugate $r'$, $(\ell^p_{\infty, r}(\mathbb{Z}))^* \simeq_L \ell^{r'}(\mathbb{Z})$. -/
def dualEquivLpConjOfQInfty {p r r' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [r.HolderConjugate r'] (hp : p ≠ ∞) (hr : r ≠ ∞) :
    StrongDual ℝ (BourgainMorreySeq p ∞ r) ≃L[ℝ] lp (fun _ : ℤ ↦ ℝ) r' :=
  let precompEquiv :
      StrongDual ℝ (BourgainMorreySeq p ∞ r) ≃L[ℝ] StrongDual ℝ (lp (fun _ : ℤ ↦ ℝ) r) :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.precomp ℝ (equivLpOfQInfty hp hr).symm.toContinuousLinearMap)
      (ContinuousLinearMap.precomp ℝ (equivLpOfQInfty hp hr).toContinuousLinearMap)
      (fun f ↦ by ext x; rfl)
      (fun g ↦ by ext y; rfl)
  precompEquiv.trans (lp.dualEquiv ℝ ℤ r' r hr).symm.toContinuousLinearEquiv

/-- Coordinate evaluation of `dualEquivLpConjOfQInfty`:
$((\mathrm{dualEquivLpConjOfQInfty})\,f)(k) = f(e^k)$. -/
@[simp, grind =]
theorem dualEquivLpConjOfQInfty_apply {p r r' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [r.HolderConjugate r'] (hp : p ≠ ∞) (hr : r ≠ ∞)
    (f : StrongDual ℝ (BourgainMorreySeq p ∞ r)) (k : ℤ) :
    dualEquivLpConjOfQInfty (r' := r') hp hr f k = f (unitVec hp.lt_top k) := by
  change (lp.dualEquiv ℝ ℤ r' r hr).symm
      (f.comp (equivLpOfQInfty hp hr).symm.toContinuousLinearMap) k = f (unitVec hp.lt_top k)
  rw [lp.dualEquiv_symm_apply]
  exact congr_arg f (by
    ext l
    simp [equivLpOfQInfty_symm_apply, unitVec_apply, lp.single_apply, Pi.single_apply])

/-- **Remark 5.6 (Reflexivity at $q = \infty$)**: for $1 \le p < \infty$ and $1 < r < \infty$
(including $p = 1$), $\ell^p_{\infty, r}(\mathbb{Z})$ is reflexive. -/
theorem surjective_inclusionInDoubleDual_qInfty {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (BourgainMorreySeq p ∞ r)) :=
  (ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff (equivLpOfQInfty hp hr)).mpr
    (lp.surjective_inclusionInDoubleDual hr₁ hr)

end BourgainMorreySeq

end QInftyCase

/-! ### Section 6: Corollary 6.8 & Remark 6.9 — Block space identification at $r = p$ -/

section BlockSpaceSelf

private theorem dualEquivLpConjSelf_dualEquivBlockSpace_apply {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) (y : BlockSpace p' q' p') (k : ℤ) :
    BourgainMorreySeq.dualEquivLpConjSelf (p' := p') hpq (hpq.trans hq.lt_top).ne
        (dualEquivBlockSpace (p := p) (q := q) (r := p) (p' := p') (q' := q') (r' := p')
          hpq hp₁ hq hp₁ (hpq.trans hq.lt_top).ne y) k =
      y k := by
  have hp : p ≠ ∞ := (hpq.trans hq.lt_top).ne
  rw [BourgainMorreySeq.dualEquivLpConjSelf_apply, dualEquivBlockSpace_apply]
  have hterm : ∀ n : ℤ,
      (BourgainMorreySeq.unitVec (p := p) (q := q) (r := p) hpq k) n * y n =
        if n = k then y k else 0 := fun n ↦ by
    rw [BourgainMorreySeq.unitVec_apply]
    split_ifs with h
    · subst h; rw [one_mul]
    · rw [zero_mul]
  simp only [hterm, tsum_ite_eq]

/-- **Corollary 6.8 (Set equality)**: for $1 < p < q < \infty$ with Hölder conjugates $p', q'$,
a sequence belongs to the block space $\mathrm{h}^{p'}_{q', p'}(\mathbb{Z})$ if and only if it
belongs to $\ell^{p'}(\mathbb{Z})$. -/
theorem memBlockSpace_self_iff {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) (y : ℤ → ℝ) :
    MemBlockSpace p' q' p' y ↔ Memℓp y p' := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · let yb : BlockSpace p' q' p' := ⟨y, hy⟩
    let z : lp (fun _ : ℤ ↦ ℝ) p' :=
      BourgainMorreySeq.dualEquivLpConjSelf (p' := p') hpq (hpq.trans hq.lt_top).ne
        (dualEquivBlockSpace (p := p) (q := q) (r := p) (p' := p') (q' := q') (r' := p')
          hpq hp₁ hq hp₁ (hpq.trans hq.lt_top).ne yb)
    have hzy : ⇑z = y := funext fun k ↦
      dualEquivLpConjSelf_dualEquivBlockSpace_apply hpq hp₁ hq yb k
    exact hzy ▸ lp.memℓp z
  · exact ⟨_, _, BlockSpace.isBlockDecomposition_zero_row (p' := p') (q' := q') ⟨y, hy⟩⟩

namespace BlockSpace

/-- **Corollary 6.8 (Exact norm identity)**: for $1 < p < q < \infty$ with Hölder conjugates
$p', q'$, every $y \in \mathrm{h}^{p'}_{q', p'}(\mathbb{Z})$ satisfies
$\|y\|_{\mathrm{h}^{p'}_{q', p'}} = C_{p, q}^{-1} \|y\|_{\ell^{p'}}$. -/
theorem norm_eq_inv_const_mul_norm_lp_self {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) (y : BlockSpace p' q' p') :
    ‖y‖ = (dyadicSelfConst p q)⁻¹ *
      ‖(⟨⇑y, (memBlockSpace_self_iff hpq hp₁ hq ⇑y).mp y.mem⟩ : lp (fun _ : ℤ ↦ ℝ) p')‖ := by
  have hp : p ≠ ∞ := (hpq.trans hq.lt_top).ne
  have hC : 0 < dyadicSelfConst p q := dyadicSelfConst_pos hpq hp
  let f : StrongDual ℝ (BourgainMorreySeq p q p) :=
    dualEquivBlockSpace (p := p) (q := q) (r := p) (p' := p') (q' := q') (r' := p')
      hpq hp₁ hq hp₁ hp y
  let z : lp (fun _ : ℤ ↦ ℝ) p' := BourgainMorreySeq.dualEquivLpConjSelf (p' := p') hpq hp f
  have hz_eq : z = ⟨⇑y, (memBlockSpace_self_iff hpq hp₁ hq ⇑y).mp y.mem⟩ := by
    ext k
    exact dualEquivLpConjSelf_dualEquivBlockSpace_apply hpq hp₁ hq y k
  have hnorm_z : ‖z‖ = dyadicSelfConst p q * ‖y‖ := by
    calc ‖z‖ = dyadicSelfConst p q * ‖f‖ :=
          BourgainMorreySeq.norm_dualEquivLpConjSelf (p' := p') hpq hp f
      _ = dyadicSelfConst p q * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]
  rw [← hz_eq, hnorm_z, inv_mul_cancel_left₀ hC.ne']

/-- **Corollary 6.8 (Banach-space isomorphism)**: for $1 < p < q < \infty$ with Hölder conjugates
$p', q'$, $\mathrm{h}^{p'}_{q', p'}(\mathbb{Z}) \simeq_L \ell^{p'}(\mathbb{Z})$. -/
def equivLpConjSelf {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) :
    BlockSpace p' q' p' ≃L[ℝ] lp (fun _ : ℤ ↦ ℝ) p' :=
  (dualEquivBlockSpace (p := p) (q := q) (r := p) (p' := p') (q' := q') (r' := p')
    hpq hp₁ hq hp₁ (hpq.trans hq.lt_top).ne).toContinuousLinearEquiv.trans
    (BourgainMorreySeq.dualEquivLpConjSelf (p' := p') hpq (hpq.trans hq.lt_top).ne)

/-- Coordinate evaluation of `BlockSpace.equivLpConjSelf`. -/
@[simp, grind =]
theorem equivLpConjSelf_apply {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) (y : BlockSpace p' q' p') (k : ℤ) :
    equivLpConjSelf (p := p) (q := q) hpq hp₁ hq y k = y k :=
  dualEquivLpConjSelf_dualEquivBlockSpace_apply hpq hp₁ hq y k

/-- Coordinate evaluation of `(BlockSpace.equivLpConjSelf).symm`. -/
@[simp, grind =]
theorem equivLpConjSelf_symm_apply {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) (z : lp (fun _ : ℤ ↦ ℝ) p') (k : ℤ) :
    (equivLpConjSelf (p := p) (q := q) (p' := p') (q' := q') hpq hp₁ hq).symm z k = z k := by
  have h := equivLpConjSelf_apply (p := p) (q := q) (p' := p') (q' := q') hpq hp₁ hq
    ((equivLpConjSelf (p := p) (q := q) (p' := p') (q' := q') hpq hp₁ hq).symm z) k
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- **Corollary 6.8 (Two-sided norm equivalence)**: there exists $C > 0$ such that
$C^{-1} \|y\|_{\ell^{p'}} \le \|y\|_{\mathrm{h}^{p'}_{q', p'}} \le C \|y\|_{\ell^{p'}}$ for
all $y \in \mathrm{h}^{p'}_{q', p'}(\mathbb{Z})$. -/
theorem exists_norm_equiv_lpConj_self {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) :
    ∃ C > (0 : ℝ), ∀ y : BlockSpace p' q' p',
      C⁻¹ * ‖equivLpConjSelf (p := p) (q := q) hpq hp₁ hq y‖ ≤ ‖y‖ ∧
        ‖y‖ ≤ C * ‖equivLpConjSelf (p := p) (q := q) hpq hp₁ hq y‖ := by
  have hp : p ≠ ∞ := (hpq.trans hq.lt_top).ne
  have hC_pos : 0 < dyadicSelfConst p q := dyadicSelfConst_pos hpq hp
  have hC_ge : 1 ≤ dyadicSelfConst p q := one_le_dyadicSelfConst hpq hp
  refine ⟨dyadicSelfConst p q, hC_pos, fun y ↦ ?_⟩
  have heq_lp : equivLpConjSelf (p := p) (q := q) hpq hp₁ hq y =
      ⟨⇑y, (memBlockSpace_self_iff hpq hp₁ hq ⇑y).mp y.mem⟩ := by
    ext k
    exact equivLpConjSelf_apply hpq hp₁ hq y k
  have hnorm :
      ‖y‖ = (dyadicSelfConst p q)⁻¹ * ‖equivLpConjSelf (p := p) (q := q) hpq hp₁ hq y‖ := by
    rw [heq_lp]
    exact norm_eq_inv_const_mul_norm_lp_self hpq hp₁ hq y
  have hinv_le : (dyadicSelfConst p q)⁻¹ ≤ dyadicSelfConst p q :=
    (inv_le_one_of_one_le₀ hC_ge).trans hC_ge
  exact ⟨hnorm.ge, hnorm.le.trans (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _))⟩

end BlockSpace

/-- The block-space norm $\|y\|_{\mathrm{h}^{p'}_{q', p'}}$ viewed directly on
$\ell^{p'}(\mathbb{Z})$ via the zero-scale block embedding. -/
def lpBlockFamilyNorm (p' q' : ℝ≥0∞) [Fact (1 ≤ p')] (y : lp (fun _ : ℤ ↦ ℝ) p') : ℝ :=
  ‖(⟨⇑y, _, _, BlockSpace.isBlockDecomposition_zero_row (p' := p') (q' := q') y⟩ :
    BlockSpace p' q' p')‖

/-- Explicit unfolding of `lpBlockFamilyNorm`. -/
theorem lpBlockFamilyNorm_def (p' q' : ℝ≥0∞) [Fact (1 ≤ p')] (y : lp (fun _ : ℤ ↦ ℝ) p') :
    lpBlockFamilyNorm p' q' y =
      ‖(⟨⇑y, _, _, BlockSpace.isBlockDecomposition_zero_row (p' := p') (q' := q') y⟩ :
        BlockSpace p' q' p')‖ := rfl

/-- Exact evaluation of `lpBlockFamilyNorm` when $1 < p < q < \infty$ and $p', q'$ are Hölder
conjugates: $\|y\|_{\mathrm{h}^{p'}_{q', p'}} = C_{p, q}^{-1} \|y\|_{\ell^{p'}}$. -/
theorem lpBlockFamilyNorm_eq_inv_const_mul_norm {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) (y : lp (fun _ : ℤ ↦ ℝ) p') :
    lpBlockFamilyNorm p' q' y = (dyadicSelfConst p q)⁻¹ * ‖y‖ := by
  let yb : BlockSpace p' q' p' :=
    ⟨⇑y, _, _, BlockSpace.isBlockDecomposition_zero_row (p' := p') (q' := q') y⟩
  have h := BlockSpace.norm_eq_inv_const_mul_norm_lp_self hpq hp₁ hq yb
  have hy_eq : (⟨⇑yb, (memBlockSpace_self_iff hpq hp₁ hq ⇑yb).mp yb.mem⟩ :
      lp (fun _ : ℤ ↦ ℝ) p') = y := by ext k; rfl
  rw [lpBlockFamilyNorm_def]
  change ‖yb‖ = _
  rwa [hy_eq] at h

/-- For every $1 < p < q < \infty$ with Hölder conjugates $p', q'$, `lpBlockFamilyNorm p' q'`
satisfies all norm axioms on $\ell^{p'}(\mathbb{Z})$ and is two-sided equivalent to
$\|\cdot\|_{\ell^{p'}}$. -/
theorem lpBlockFamilyNorm_norm_equiv {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) :
    (∀ y : lp (fun _ : ℤ ↦ ℝ) p', 0 ≤ lpBlockFamilyNorm p' q' y) ∧
      (∀ y : lp (fun _ : ℤ ↦ ℝ) p', lpBlockFamilyNorm p' q' y = 0 ↔ y = 0) ∧
      (∀ (c : ℝ) (y : lp (fun _ : ℤ ↦ ℝ) p'),
        lpBlockFamilyNorm p' q' (c • y) = |c| * lpBlockFamilyNorm p' q' y) ∧
      (∀ y z : lp (fun _ : ℤ ↦ ℝ) p',
        lpBlockFamilyNorm p' q' (y + z) ≤ lpBlockFamilyNorm p' q' y + lpBlockFamilyNorm p' q' z) ∧
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ y : lp (fun _ : ℤ ↦ ℝ) p',
        c₁ * ‖y‖ ≤ lpBlockFamilyNorm p' q' y ∧ lpBlockFamilyNorm p' q' y ≤ c₂ * ‖y‖ := by
  have hC : 0 < (dyadicSelfConst p q)⁻¹ :=
    inv_pos.mpr (dyadicSelfConst_pos hpq (hpq.trans hq.lt_top).ne)
  have hval := lpBlockFamilyNorm_eq_inv_const_mul_norm (p := p) (q := q) (p' := p') (q' := q')
    hpq hp₁ hq
  refine ⟨fun y ↦ by rw [hval y]; exact mul_nonneg hC.le (norm_nonneg y), fun y ↦ ?_,
    fun c y ↦ ?_, fun y z ↦ ?_, (dyadicSelfConst p q)⁻¹, hC, (dyadicSelfConst p q)⁻¹, hC,
    fun y ↦ by rw [hval y]; exact ⟨le_rfl, le_rfl⟩⟩
  · rw [hval y, mul_eq_zero, or_iff_right hC.ne', norm_eq_zero]
  · rw [hval (c • y), hval y, norm_smul, Real.norm_eq_abs]; ring
  · rw [hval (y + z), hval y, hval z, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le y z) hC.le

/-- **Remark 6.9**: for fixed $1 < p < \infty$ with conjugate exponent $p'$, as $q$ varies over
$(p, \infty)$, the block norms $\|\cdot\|_{\mathrm{h}^{p'}_{q', p'}}$ form an uncountable family
of pairwise distinct equivalent norms on $\ell^{p'}(\mathbb{Z})$. -/
theorem uncountable_blockNorms_lpConj {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [p.HolderConjugate p'] (hp₁ : 1 < p) (hp : p ≠ ∞) :
    ¬ (Set.range fun q : Set.Ioi p.toReal ↦
      lpBlockFamilyNorm p' (ENNReal.ofReal q.1).conjExponent).Countable := by
  have heval : ∀ q ∈ Set.Ioi p.toReal,
      lpBlockFamilyNorm p' (ENNReal.ofReal q).conjExponent (lp.single p' (0 : ℤ) (1 : ℝ)) =
        (dyadicSelfConst p (ENNReal.ofReal q))⁻¹ := by
    intro q hq
    let Q : ℝ≥0∞ := ENNReal.ofReal q
    have hpQ : p < Q := p_lt_ofReal_of_mem_Ioi hp hq
    have hQ_ne : Q ≠ ∞ := ENNReal.ofReal_ne_top
    have hQ₁ : 1 < Q := hp₁.trans hpQ
    have hconjQ : Q.HolderConjugate Q.conjExponent := ENNReal.HolderConjugate.conjExponent hQ₁.le
    have : Fact (1 ≤ Q.conjExponent) :=
      ⟨ENNReal.HolderConjugate.one_le (p := Q.conjExponent) (q := Q)⟩
    have : Fact (Q.conjExponent < p') :=
      ⟨holderConjugate_lt (p := p) (q := Q) (p' := p') (q' := Q.conjExponent) hp₁ hpQ hQ_ne⟩
    rw [lpBlockFamilyNorm_eq_inv_const_mul_norm hpQ hp₁ hQ_ne,
      lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p')), norm_one, mul_one]
  refine uncountable_range_Ioi p.toReal
    (f := fun q : ℝ ↦ lpBlockFamilyNorm p' (ENNReal.ofReal q).conjExponent)
    fun q₁ hq₁ q₂ hq₂ hfun ↦ ?_
  have h1 := congr_fun hfun (lp.single p' (0 : ℤ) (1 : ℝ))
  dsimp only at h1
  rw [heval q₁ hq₁, heval q₂ hq₂, inv_inj] at h1
  exact (strictAntiOn_dyadicSelfConst hp).injOn hq₁ hq₂ h1

end BlockSpaceSelf

end Papers.arxiv_2602_00322

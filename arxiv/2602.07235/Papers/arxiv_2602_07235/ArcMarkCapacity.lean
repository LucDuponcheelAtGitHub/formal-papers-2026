module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Sajani Vithana, Carol Xuan
   Long, Oliver Kosut, Lalitha Sankar, Flavio P. Calmon, "ArcMark: Distortion-Free Multi-Byte
   LLM Watermark via Optimal Transport", arXiv:2602.07235 (v2),
   https://arxiv.org/abs/2602.07235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2602_07235.ArcMarkChannel
public import Papers.arxiv_2602_07235.ArcMarkScheme
public import Papers.arxiv_2602_07235.RandomLinearCoding
public import Papers.arxiv_2602_07235.UniformPairs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Capacity Achievability for ArcMark (Theorem 4.3 and Sharp `r = 2 * N` Repair)

Formalizes the induced channel, ML decoding optimality, mutual information evaluation, operational
error equivalence, and capacity achievability theorems of `arXiv:2602.07235v2`
(Theorem 4.3, Appendix E in `mydraft.tex`), covering both `r = N`
(`Even N`) and the sharp repair `r = 2 * N` (valid for all `N ≥ 2`):
`avg_toReal_couplingCondPMF_pairTokenPMF{,_eq_dist,_eq_estDist}`, `arcMarkPairChannel`,
`toReal_arcMarkPairChannel_apply_eq_{rank,estDist}`, `arcMarkDecode_isMLDecoder`,
`avgBlockError_arcMarkDecode_le_linearMLBlockCode`, `channelOutputPMF_uniform_arcMarkPairChannel`,
`pmfShannonEntropyReal_arcMarkPairChannel`, `channelMutualInfo_arcMarkPairChannel`,
`schemeErrProb_arcMarkWatermarkScheme_eq_avgBlockError`,
`arcMark_achieves_capacity_{of_isCapOptimalShift,even,double_r}`, and
`isAchievableWatermarkRateFor_arcMark_{even,double_r}`.

See `README.md#formalization-notes` for the `r = N` parity requirement (`Even N`).
-/

public section

namespace Papers.arxiv_2602_07235

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped BigOperators ENNReal NNReal

section LikelihoodAndChannel

private lemma pair_other_inj {N : ℕ} {x : Fin N} {p₁ p₂ : OrderedPair N}
    (h1 : p₁.1.1 = x ∨ p₁.1.2 = x) (h2 : p₂.1.1 = x ∨ p₂.1.2 = x)
    (heq : (if p₁.1.1 = x then p₁.1.2 else p₁.1.1) =
      if p₂.1.1 = x then p₂.1.2 else p₂.1.1) : p₁ = p₂ := by
  have hp₁ : p₁.1.1.1 < p₁.1.2.1 := p₁.2; have hp₂ : p₂.1.1.1 < p₂.1.2.1 := p₂.2
  by_cases ha : p₁.1.1 = x <;> by_cases hb : p₂.1.1 = x <;>
    · simp [ha, hb] at heq; simp only [Fin.ext_iff] at h1 h2 heq ha hb
      exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private lemma pairNearestToken_mem_pair {N r : ℕ} (π : Equiv.Perm (Fin N)) (c : ZMod N)
    (p : OrderedPair N) (v : ZMod r) :
    pairNearestToken N r π c p v = p.1.1 ∨ pairNearestToken N r π c p v = p.1.2 := by
  rw [pairNearestToken_def]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Exact rank likelihood (Appendix E, `mydraft.tex`): averaging the deterministic
optimal coupling over `OrderedPair N` gives `(N - 1 - angleRank ... x) / C(N, 2)`. -/
theorem avg_toReal_couplingCondPMF_pairTokenPMF {N r : ℕ} [NeZero N] [NeZero r]
    (hr : IsCapOptimalShift N r) (π : Equiv.Perm (Fin N)) (c : ZMod N) (v : ZMod r) (x : Fin N) :
    (N.choose 2 : ℝ)⁻¹ * ∑ p : OrderedPair N,
        (couplingCondPMF
          (arcMarkOptimalPlan N N r (Real.pi / (2 * N)) π c (pairTokenPMF p))
          (arcMarkOptimalPlan_isCoupling N N r (Real.pi / (2 * N)) π c (pairTokenPMF p))
          v x).toReal =
      ((N - 1 - angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v) x : ℕ) : ℝ) /
        (N.choose 2 : ℝ) := by
  classical
  let z := targetAngle N r (Real.pi / (2 * N)) c v
  have h1 := fun p ↦ pairNearestToken_eq_fst_iff π c p v
  have h2 := fun p ↦ pairNearestToken_eq_snd_iff hr π c p v
  have hpt : ∀ p : OrderedPair N, (couplingCondPMF (arcMarkOptimalPlan N N r (Real.pi / (2 * N)) π c
      (pairTokenPMF p)) (arcMarkOptimalPlan_isCoupling N N r (Real.pi / (2 * N)) π c
      (pairTokenPMF p)) v x).toReal = if x = pairNearestToken N r π c p v then (1 : ℝ) else 0 :=
    fun p ↦ by
      rw [couplingCondPMF_arcMarkOptimalPlan_pairTokenPMF hr, PMF.pure_apply]; split_ifs <;> simp
  simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter fun p : OrderedPair N ↦ x = pairNearestToken N r π c p v).card =
      (Finset.univ.filter fun y : Fin N ↦
        dist (tokenAngle N π x) z < dist (tokenAngle N π y) z).card := by
    refine Finset.card_bij (fun p _ ↦ if p.1.1 = x then p.1.2 else p.1.1) ?_ ?_ ?_
    · intro p hp; have hp' := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hx1 : p.1.1 = x
      · simpa [hx1, z] using (h1 p).mp (hp'.symm.trans hx1.symm)
      · have hx2 : p.1.2 = x := ((pairNearestToken_mem_pair π c p v).resolve_left fun h ↦
          hx1 (hp'.trans h).symm).symm.trans hp'.symm
        simpa [hx1, hx2, z] using (h2 p).mp (hp'.symm.trans hx2.symm)
    · intro p₁ hp₁ p₂ hp₂ heq
      have hm1 := (Finset.mem_filter.mp hp₁).2; have hm2 := (Finset.mem_filter.mp hp₂).2
      exact pair_other_inj
        ((pairNearestToken_mem_pair π c p₁ v).imp (·.symm.trans hm1.symm) (·.symm.trans hm1.symm))
        ((pairNearestToken_mem_pair π c p₂ v).imp (·.symm.trans hm2.symm) (·.symm.trans hm2.symm))
        heq
    · intro y hy; have hygt := (Finset.mem_filter.mp hy).2
      have hxy : x ≠ y := fun h ↦ by subst h; exact lt_irrefl _ hygt
      rcases lt_or_gt_of_ne hxy.symm with hlt | hgt
      · exact ⟨⟨(y, x), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((h2 ⟨(y, x), hlt⟩).mpr hygt).symm⟩, by simp [hlt.ne]⟩
      · exact ⟨⟨(x, y), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((h1 ⟨(x, y), hgt⟩).mpr hygt).symm⟩, by simp⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun y : Fin N ↦ dist (tokenAngle N π y) z < dist (tokenAngle N π x) z)
  have hnot_eq : (Finset.univ.filter fun y : Fin N ↦
      ¬ dist (tokenAngle N π y) z < dist (tokenAngle N π x) z).card =
      (Finset.univ.filter fun y : Fin N ↦
        dist (tokenAngle N π x) z < dist (tokenAngle N π y) z).card + 1 := by
    rw [show Finset.univ.filter (fun y : Fin N ↦
          ¬ dist (tokenAngle N π y) z < dist (tokenAngle N π x) z) =
        insert x (Finset.univ.filter fun y : Fin N ↦
          dist (tokenAngle N π x) z < dist (tokenAngle N π y) z) by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ if hyx : y = x then Or.inl hyx else Or.inr (lt_of_le_of_ne (not_lt.mp h)
        fun heq ↦ hyx (injective_dist_tokenAngle_targetAngle hr π c v heq.symm)),
        by rintro (rfl | hy); exacts [lt_irrefl _, hy.not_gt]⟩,
      Finset.card_insert_of_notMem (by simp)]
  rw [Finset.card_univ, Fintype.card_fin, hnot_eq] at hpart
  have hcard_eq : (Finset.univ.filter fun y : Fin N ↦
      dist (tokenAngle N π x) z < dist (tokenAngle N π y) z).card = N - 1 - angleRank N π z x := by
    rw [angleRank_def]; omega
  rw [hcard, hcard_eq, div_eq_inv_mul]

/-- Exact linear-in-distance likelihood formula (Appendix E, `mydraft.tex`). -/
theorem avg_toReal_couplingCondPMF_pairTokenPMF_eq_dist {N r : ℕ} [NeZero N] [NeZero r]
    (hr : IsCapOptimalShift N r) (π : Equiv.Perm (Fin N)) (c : ZMod N) (v : ZMod r) (x : Fin N) :
    (N.choose 2 : ℝ)⁻¹ * ∑ p : OrderedPair N,
        (couplingCondPMF
          (arcMarkOptimalPlan N N r (Real.pi / (2 * N)) π c (pairTokenPMF p))
          (arcMarkOptimalPlan_isCoupling N N r (Real.pi / (2 * N)) π c (pairTokenPMF p))
          v x).toReal =
      ((N : ℝ) / (Real.pi * (N.choose 2 : ℝ))) *
        ((Real.pi - Real.pi / (2 * (N : ℝ))) -
          dist (tokenAngle N π x) (targetAngle N r (Real.pi / (2 * N)) c v)) := by
  rw [avg_toReal_couplingCondPMF_pairTokenPMF hr, dist_tokenAngle_targetAngle_eq hr]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hle := Nat.le_sub_one_of_lt (angleRank_lt π (targetAngle N r (Real.pi / (2 * N)) c v) x)
  rw [Nat.cast_sub hle, Nat.cast_sub (NeZero.pos N), Nat.cast_one]
  field_simp [Real.pi_ne_zero, hNpos.ne']; ring

/-- Exact decoded-distance likelihood formula (Appendix E, `mydraft.tex`) in terms of
`dist (codeSymbolAngle N (π / (2 * N)) c) (estCodeAngle N r π x v)`. -/
theorem avg_toReal_couplingCondPMF_pairTokenPMF_eq_estDist {N r : ℕ} [NeZero N] [NeZero r]
    (hr : IsCapOptimalShift N r) (π : Equiv.Perm (Fin N)) (c : ZMod N) (v : ZMod r) (x : Fin N) :
    (N.choose 2 : ℝ)⁻¹ * ∑ p : OrderedPair N,
        (couplingCondPMF
          (arcMarkOptimalPlan N N r (Real.pi / (2 * N)) π c (pairTokenPMF p))
          (arcMarkOptimalPlan_isCoupling N N r (Real.pi / (2 * N)) π c (pairTokenPMF p))
          v x).toReal =
      ((N : ℝ) / (Real.pi * (N.choose 2 : ℝ))) *
        ((Real.pi - Real.pi / (2 * (N : ℝ))) -
          dist (codeSymbolAngle N (Real.pi / (2 * N)) c) (estCodeAngle N r π x v)) := by
  rw [avg_toReal_couplingCondPMF_pairTokenPMF_eq_dist hr, ← dist_targetAngle_tokenAngle, dist_comm]

/-- Induced discrete memoryless channel of ArcMark for `φ = π / (2 * N)` under uniform random token
pairs `pairTokenPMF p` (`p ~ uniformPairMeasure N`) and uniform secret `(v, π) ~
arcMarkSecretMeasure N r`. (Falls back to `PMF.uniformFintype` when `N < 2`.) -/
@[nolint defsWithUnderscore]
noncomputable def arcMarkPairChannel (N r : ℕ) [NeZero N] [NeZero r] :
    DiscreteChannel (ZMod N) (Fin N × ZMod r × Equiv.Perm (Fin N)) := fun c ↦
  if hN : 2 ≤ N then
    (PMF.uniformFintype (ZMod r × Equiv.Perm (Fin N))).bind fun s ↦
      (@PMF.uniformFintype (OrderedPair N) _ (nonempty_orderedPair hN)).bind fun p ↦
        (couplingCondPMF
          (arcMarkOptimalPlan N N r (Real.pi / (2 * N)) s.2 c (pairTokenPMF p))
          (arcMarkOptimalPlan_isCoupling N N r (Real.pi / (2 * N)) s.2 c (pairTokenPMF p))
          s.1).map fun x ↦ (x, s.1, s.2)
  else PMF.uniformFintype (Fin N × ZMod r × Equiv.Perm (Fin N))

lemma arcMarkPairChannel_def (N r : ℕ) [NeZero N] [NeZero r] :
    arcMarkPairChannel N r = fun c ↦ if hN : 2 ≤ N then
      (PMF.uniformFintype (ZMod r × Equiv.Perm (Fin N))).bind fun s ↦
        (@PMF.uniformFintype (OrderedPair N) _ (nonempty_orderedPair hN)).bind fun p ↦
          (couplingCondPMF
            (arcMarkOptimalPlan N N r (Real.pi / (2 * N)) s.2 c (pairTokenPMF p))
            (arcMarkOptimalPlan_isCoupling N N r (Real.pi / (2 * N)) s.2 c (pairTokenPMF p))
            s.1).map fun x ↦ (x, s.1, s.2)
    else PMF.uniformFintype (Fin N × ZMod r × Equiv.Perm (Fin N)) := by rfl

theorem arcMarkPairChannel_apply (N r : ℕ) [NeZero N] [NeZero r] (hN : 2 ≤ N)
    (c : ZMod N) (x : Fin N) (v : ZMod r) (π : Equiv.Perm (Fin N)) :
    arcMarkPairChannel N r c (x, v, π) =
      ((r : ℝ≥0∞) * (N.factorial : ℝ≥0∞))⁻¹ *
        ((N.choose 2 : ℝ≥0∞)⁻¹ * ∑ p : OrderedPair N,
          couplingCondPMF
            (arcMarkOptimalPlan N N r (Real.pi / (2 * N)) π c (pairTokenPMF p))
            (arcMarkOptimalPlan_isCoupling N N r (Real.pi / (2 * N)) π c (pairTokenPMF p))
            v x) := by
  classical
  rw [arcMarkPairChannel_def]; dsimp only; split_ifs; rw [PMF.bind_apply, tsum_fintype,
    Finset.sum_eq_single (v, π)]
  · rw [PMF.uniformFintype_apply, Fintype.card_prod, ZMod.card, Fintype.card_perm, Fintype.card_fin,
      Nat.cast_mul]; congr 1
    rw [PMF.bind_apply, tsum_fintype]; simp_rw [PMF.uniformFintype_apply, card_orderedPair]
    rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single x (fun _ _ hx ↦ by simp [hx.symm])
      (fun h ↦ absurd (Finset.mem_univ x) h)]; simp
  · intro s _ hs; rw [PMF.bind_apply, tsum_fintype, mul_eq_zero]; right
    refine Finset.sum_eq_zero fun p _ ↦ by
      rw [mul_eq_zero]; right; rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun x' _ ↦ ?_
      have hne : (x, v, π) ≠ (x', s.1, s.2) := fun h ↦
        hs (Prod.ext (congrArg (fun z ↦ z.2.1) h).symm (congrArg (fun z ↦ z.2.2) h).symm)
      simp [hne]
  · exact fun h ↦ absurd (Finset.mem_univ (v, π)) h

/-- Closed-form rank transition probability for `arcMarkPairChannel N r` under
`IsCapOptimalShift N r`. -/
theorem toReal_arcMarkPairChannel_apply_eq_rank {N r : ℕ} [NeZero N] [NeZero r]
    (hN : 2 ≤ N) (hr : IsCapOptimalShift N r) (c : ZMod N) (x : Fin N) (v : ZMod r)
    (π : Equiv.Perm (Fin N)) :
    (arcMarkPairChannel N r c (x, v, π)).toReal =
      ((r : ℝ) * (N.factorial : ℝ))⁻¹ *
        (((N - 1 - angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v) x : ℕ) : ℝ) /
          (N.choose 2 : ℝ)) := by
  rw [arcMarkPairChannel_apply N r hN c x v π, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sum fun p _ ↦ PMF.apply_ne_top _ _]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [avg_toReal_couplingCondPMF_pairTokenPMF hr]

/-- Closed-form linear-in-distance transition probability for `arcMarkPairChannel N r`. -/
theorem toReal_arcMarkPairChannel_apply_eq_estDist {N r : ℕ} [NeZero N] [NeZero r]
    (hN : 2 ≤ N) (hr : IsCapOptimalShift N r) (c : ZMod N) (x : Fin N) (v : ZMod r)
    (π : Equiv.Perm (Fin N)) :
    (arcMarkPairChannel N r c (x, v, π)).toReal =
      ((r : ℝ) * (N.factorial : ℝ))⁻¹ *
        (((N : ℝ) / (Real.pi * (N.choose 2 : ℝ))) *
          ((Real.pi - Real.pi / (2 * (N : ℝ))) -
            dist (codeSymbolAngle N (Real.pi / (2 * N)) c) (estCodeAngle N r π x v))) := by
  rw [toReal_arcMarkPairChannel_apply_eq_rank hN hr, ← avg_toReal_couplingCondPMF_pairTokenPMF hr,
    avg_toReal_couplingCondPMF_pairTokenPMF_eq_estDist hr]

end LikelihoodAndChannel

section MLDecoding

/-- **ML optimality of `arcMarkDecode`** (Appendix E, `mydraft.tex`): with `φ = π / (2 * N)` and
`f = arcMarkLogPenalty (π - π / (2 * N))`, minimizing `arcMarkPenaltyScore` maximizes the
extended channel likelihood `dmcExtend n (arcMarkPairChannel N r)` (including at the boundary
`d = d_max` where likelihood vanishes and `f d = ⊤`). -/
theorem arcMarkDecode_isMLDecoder {N r k n : ℕ} [NeZero N] [NeZero r]
    (hN : 2 ≤ N) (hr : IsCapOptimalShift N r) (G : Matrix (Fin k) (Fin n) (ZMod N))
    (y : Fin n → Fin N × ZMod r × Equiv.Perm (Fin N)) (m : Fin (2 ^ k)) :
    dmcExtend n (arcMarkPairChannel N r)
        (arcMarkCodeword G (finPowTwoEquivBitVec k m)) y ≤
      dmcExtend n (arcMarkPairChannel N r)
        (arcMarkCodeword G (finPowTwoEquivBitVec k
          (arcMarkDecode (Real.pi / (2 * N)) G
            (arcMarkLogPenalty (Real.pi - Real.pi / (2 * N)))
            (fun t ↦ (y t).1) (fun t ↦ ((y t).2.1, (y t).2.2))))) y := by
  let φ : ℝ := Real.pi / (2 * (N : ℝ)); let dMax : ℝ := Real.pi - Real.pi / (2 * (N : ℝ))
  let f : ℝ → WithTop ℝ := arcMarkLogPenalty dMax
  let enc : Fin (2 ^ k) → Fin n → ZMod N := fun m' ↦ arcMarkCodeword G (finPowTwoEquivBitVec k m')
  let m₀ : Fin (2 ^ k) := arcMarkDecode φ G f (fun t ↦ (y t).1) (fun t ↦ ((y t).2.1, (y t).2.2))
  let d : Fin (2 ^ k) → Fin n → ℝ := fun m' t ↦
    dist (estCodeAngle N r (y t).2.2 (y t).1 (y t).2.1) (codeSymbolAngle N φ (enc m' t))
  let C : ℝ := ((r : ℝ) * (N.factorial : ℝ))⁻¹ * ((N : ℝ) / (Real.pi * (N.choose 2 : ℝ)))
  have hdMax_pos : 0 < dMax := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp only [dMax]; linarith [div_lt_self Real.pi_pos (by linarith : (1 : ℝ) < 2 * (N : ℝ))]
  have hC_pos : 0 < C := by
    have := Nat.pos_of_ne_zero (neZero_choose_two hN).ne; have := NeZero.pos r
    have := NeZero.pos N; have := Nat.factorial_pos N; dsimp only [C]; positivity
  have hle : ∀ m' t, d m' t ≤ dMax := fun m' t ↦ by
    dsimp only [d]; rw [dist_comm]; exact dist_codeSymbolAngle_estCodeAngle_le_dMax hr _ _ _ _
  have hW_eq : ∀ m' t, (arcMarkPairChannel N r (enc m' t) (y t)).toReal = C * (dMax - d m' t) :=
    fun m' t ↦ by
      have h := toReal_arcMarkPairChannel_apply_eq_estDist hN hr (enc m' t)
        (y t).1 (y t).2.1 (y t).2.2
      change (arcMarkPairChannel N r (enc m' t) (y t)).toReal = _ at h
      rw [h]; dsimp only [C, dMax, d, φ]; rw [dist_comm, mul_assoc]
  by_cases hm_lt : ∀ t : Fin n, d m t < dMax
  · have hscore : ∀ m' : Fin (2 ^ k), (∀ t, d m' t < dMax) →
        arcMarkPenaltyScore φ G f (fun t ↦ (y t).1) (fun t ↦ ((y t).2.1, (y t).2.2)) m' =
          ((∑ t : Fin n, -Real.log (1 - d m' t / dMax) : ℝ) : WithTop ℝ) := fun m' hm' ↦ by
      rw [arcMarkPenaltyScore_apply, Finset.sum_congr rfl fun t _ ↦ by
        change f (d m' t) = _; exact arcMarkLogPenalty_of_lt (hm' t), WithTop.coe_sum]
    have hdec_le := arcMarkDecode_le φ G f (fun t ↦ (y t).1) (fun t ↦ ((y t).2.1, (y t).2.2)) m
    change arcMarkPenaltyScore φ G f (fun t ↦ (y t).1) (fun t ↦ ((y t).2.1, (y t).2.2)) m₀ ≤ _
      at hdec_le
    rw [hscore m hm_lt] at hdec_le
    have hm₀_lt : ∀ t : Fin n, d m₀ t < dMax := fun t ↦ by
      by_contra hnot
      have htop_t : f (d m₀ t) = ⊤ := arcMarkLogPenalty_of_le (not_lt.mp hnot)
      have htop : arcMarkPenaltyScore φ G f (fun t ↦ (y t).1)
          (fun t ↦ ((y t).2.1, (y t).2.2)) m₀ = ⊤ := by
        rw [arcMarkPenaltyScore_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)]
        change f (d m₀ t) + _ = ⊤; rw [htop_t, WithTop.top_add]
      rw [htop] at hdec_le; exact not_le_of_gt (WithTop.coe_lt_top _) hdec_le
    rw [hscore m₀ hm₀_lt, WithTop.coe_le_coe] at hdec_le
    have hsum_log : ∑ t : Fin n, Real.log (1 - d m t / dMax) ≤
        ∑ t : Fin n, Real.log (1 - d m₀ t / dMax) := by
      simp_rw [Finset.sum_neg_distrib] at hdec_le; linarith
    have hexp_eq : ∀ m' : Fin (2 ^ k), (∀ t, d m' t < dMax) → ∏ t : Fin n, (1 - d m' t / dMax) =
        Real.exp (∑ t : Fin n, Real.log (1 - d m' t / dMax)) := fun m' hm' ↦ by
      rw [Real.exp_sum]; exact Finset.prod_congr rfl fun t _ ↦
        (Real.exp_log (sub_pos.mpr ((div_lt_one hdMax_pos).mpr (hm' t)))).symm
    have hexp_le : ∏ t : Fin n, (1 - d m t / dMax) ≤ ∏ t : Fin n, (1 - d m₀ t / dMax) := by
      rw [hexp_eq m hm_lt, hexp_eq m₀ hm₀_lt]; exact Real.exp_le_exp.mpr hsum_log
    have hmul := mul_le_mul_of_nonneg_left hexp_le
      (pow_nonneg (mul_nonneg hC_pos.le hdMax_pos.le) n)
    have hprod_eq : ∀ m' : Fin (2 ^ k), (C * dMax) ^ n * ∏ t : Fin n, (1 - d m' t / dMax) =
        (dmcExtend n (arcMarkPairChannel N r) (enc m') y).toReal := fun m' ↦ by
      rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod, show (C * dMax) ^ n =
          ∏ _ : Fin n, (C * dMax) by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t _ ↦ by rw [hW_eq m' t]; field_simp [hdMax_pos.ne']
    rw [hprod_eq m, hprod_eq m₀] at hmul
    exact (ENNReal.toReal_le_toReal ((dmcExtend n _ _).apply_ne_top y)
      ((dmcExtend n _ _).apply_ne_top y)).mp hmul
  · push Not at hm_lt; obtain ⟨t₀, ht₀⟩ := hm_lt
    have h0r : (arcMarkPairChannel N r (enc m t₀) (y t₀)).toReal = 0 := by
      rw [hW_eq m t₀, le_antisymm ht₀ (hle m t₀), sub_self, mul_zero]
    have h0 := ((ENNReal.toReal_eq_zero_iff _).mp h0r).resolve_right (PMF.apply_ne_top _ _)
    rw [dmcExtend_apply, PMF.pi_apply, Finset.prod_eq_zero (Finset.mem_univ t₀) h0]; exact zero_le

/-- Average block error of `arcMarkDecode` on `arcMarkPairChannel N r` is at most that of the
channel ML decoder `linearMLBlockCode (arcMarkPairChannel N r) G`. -/
theorem avgBlockError_arcMarkDecode_le_linearMLBlockCode {N r k n : ℕ} [NeZero N] [NeZero r]
    (hN : 2 ≤ N) (hr : IsCapOptimalShift N r) (G : Matrix (Fin k) (Fin n) (ZMod N)) :
    avgBlockError (arcMarkPairChannel N r)
        ⟨fun m ↦ arcMarkCodeword G (finPowTwoEquivBitVec k m),
          fun y ↦ arcMarkDecode (Real.pi / (2 * N)) G
            (arcMarkLogPenalty (Real.pi - Real.pi / (2 * N)))
            (fun t ↦ (y t).1) (fun t ↦ ((y t).2.1, (y t).2.2))⟩ ≤
      avgBlockError (arcMarkPairChannel N r) (linearMLBlockCode (arcMarkPairChannel N r) G) := by
  have heq : linearMLBlockCode (arcMarkPairChannel N r) G =
      ⟨fun m ↦ arcMarkCodeword G (finPowTwoEquivBitVec k m),
        (linearMLBlockCode (arcMarkPairChannel N r) G).decoder⟩ :=
    ChannelBlockCode.ext (funext fun m ↦ linearMLBlockCode_encoder _ _ m) rfl
  rw [heq]; exact avgBlockError_le_of_isMLDecoder (arcMarkPairChannel N r) _ _
    (arcMarkDecode_isMLDecoder hN hr G) (linearMLBlockCode (arcMarkPairChannel N r) G).decoder

end MLDecoding

section ChannelMutualInfo

private noncomputable def zmodAngle (N : ℕ) (j : ZMod N) : AddCircle (2 * Real.pi) :=
  ((2 * Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi))

private lemma zmodAngle_sub {N : ℕ} [NeZero N] (a b : ZMod N) :
    zmodAngle N (a - b) = zmodAngle N a - zmodAngle N b := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hval : (((a - b).val : ℕ) : ℤ) = ((a.val : ℤ) - (b.val : ℤ)) % (N : ℤ) := by
    rw [show a - b = (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ZMod N) from by simp, ZMod.val_intCast]
  let q : ℤ := ((a.val : ℤ) - (b.val : ℤ)) / (N : ℤ)
  have hq : ((a - b).val : ℝ) = (a.val : ℝ) - (b.val : ℝ) - (q : ℝ) * (N : ℝ) := by
    exact_mod_cast (by rw [hval, Int.emod_def]; ring :
      (((a - b).val : ℕ) : ℤ) = (a.val : ℤ) - (b.val : ℤ) - q * N)
  rw [zmodAngle, zmodAngle, zmodAngle, hq, ← AddCircle.coe_sub,
    show 2 * Real.pi * ((a.val : ℝ) - (b.val : ℝ) - (q : ℝ) * (N : ℝ)) / (N : ℝ) =
      (2 * Real.pi * (a.val : ℝ) / (N : ℝ) - 2 * Real.pi * (b.val : ℝ) / (N : ℝ)) +
        ((-q : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hN0]; ring,
    AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
    add_zero]

private lemma sum_fin_sub_one_eq_choose_two (N : ℕ) :
    ∑ k : Fin N, (N - 1 - k.1) = N.choose 2 := by
  have hrev : ∑ k : Fin N, (N - 1 - k.1) = ∑ k : Fin N, (Fin.revPerm k).1 :=
    Finset.sum_congr rfl fun k _ ↦ by simp [Fin.revPerm, Fin.val_rev]; omega
  rw [hrev, Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin N)) (fun k : Fin N ↦ k.1),
    Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ t), Finset.sum_range_id, Nat.choose_two_right]

private lemma sum_rank_sub_c_eq_choose_two {N r : ℕ} [NeZero N] (hr : IsCapOptimalShift N r)
    (π : Equiv.Perm (Fin N)) (v : ZMod r) (x : Fin N) :
    ∑ c : ZMod N,
        ((N - 1 - angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v) x : ℕ) : ℝ) =
      (N.choose 2 : ℝ) := by
  let β : AddCircle (2 * Real.pi) :=
    ((Real.pi / (2 * (N : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) + secretShiftAngle r v
  let e : ZMod N → (Fin N ≃ ZMod N) := fun c ↦
    { toFun := fun y ↦ (((π y).1 : ℕ) : ZMod N) - c
      invFun := fun j ↦ π.symm ⟨(j + c).val, ZMod.val_lt _⟩
      left_inv := fun y ↦ by simp [Nat.mod_eq_of_lt (π y).2]
      right_inv := fun j ↦ by simp }
  have hdist : ∀ (c : ZMod N) (y : Fin N),
      dist (tokenAngle N π y) (targetAngle N r (Real.pi / (2 * N)) c v) =
        dist (zmodAngle N (e c y)) β := fun c y ↦ by
    rw [dist_eq_norm, dist_eq_norm, targetAngle_def, codeSymbolAngle_apply, add_assoc,
      show tokenAngle N π y = zmodAngle N (((π y).1 : ℕ) : ZMod N) from by
        rw [tokenAngle_apply, zmodAngle, ZMod.val_natCast, Nat.mod_eq_of_lt (π y).2]]
    congr 1; change zmodAngle N (((π y).1 : ℕ) : ZMod N) - (zmodAngle N c + β) =
      zmodAngle N ((((π y).1 : ℕ) : ZMod N) - c) - β; rw [zmodAngle_sub]; abel
  let rk0 : Fin N → ℕ := angleRank N π (targetAngle N r (Real.pi / (2 * N)) 0 v)
  have hrank_eq : ∀ c : ZMod N, angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v) x =
      rk0 ((e 0).symm (e c x)) := fun c ↦ by
    rw [angleRank_def]; dsimp only [rk0]; rw [angleRank_def]
    refine Finset.card_bij (fun y _ ↦ (e 0).symm (e c y))
      (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hy' := (Finset.mem_filter.mp hy).2; rw [hdist c y, hdist c x] at hy'
        rwa [hdist 0 _, hdist 0 _, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩)
      (fun _ _ _ _ heq ↦ (e c).injective ((e 0).symm.injective heq))
      (fun y' hy' ↦ ⟨(e c).symm (e 0 y'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hy'' := (Finset.mem_filter.mp hy').2
        rw [hdist 0 y', hdist 0 _, Equiv.apply_symm_apply] at hy''
        rwa [hdist c _, hdist c x, Equiv.apply_symm_apply]⟩, by simp⟩)
  let ψ : ZMod N ≃ Fin N :=
    { toFun := fun c ↦ (e 0).symm (e c x), invFun := fun y ↦ e 0 x - e 0 y
      left_inv := fun c ↦ by dsimp only [e]; simp
      right_inv := fun y ↦ by dsimp only [e]; simp [Nat.mod_eq_of_lt (π y).2] }
  let ρ : Fin N ≃ Fin N := Equiv.ofBijective
    (fun y : Fin N ↦ (⟨rk0 y, angleRank_lt π _ y⟩ : Fin N))
    (bijective_angleRank_targetAngle hr π 0 v)
  simp_rw [hrank_eq, show ∀ c, (e 0).symm (e c x) = ψ c from fun _ ↦ rfl]
  rw [Equiv.sum_comp ψ (fun y : Fin N ↦ ((N - 1 - rk0 y : ℕ) : ℝ))]
  simp_rw [show ∀ y : Fin N, rk0 y = (ρ y).1 from fun _ ↦ rfl]
  rw [Equiv.sum_comp ρ (fun k : Fin N ↦ ((N - 1 - k.1 : ℕ) : ℝ)), ← Nat.cast_sum,
    sum_fin_sub_one_eq_choose_two]

/-- Uniform input `PMF.uniformFintype (ZMod N)` induces the uniform output distribution on
`Fin N × ZMod r × Equiv.Perm (Fin N)` across `arcMarkPairChannel N r`. -/
theorem channelOutputPMF_uniform_arcMarkPairChannel {N r : ℕ} [NeZero N] [NeZero r]
    (hN : 2 ≤ N) (hr : IsCapOptimalShift N r) :
    channelOutputPMF (PMF.uniformFintype (ZMod N)) (arcMarkPairChannel N r) =
      PMF.uniformFintype (Fin N × ZMod r × Equiv.Perm (Fin N)) := by
  ext ⟨x, v, π⟩
  refine (ENNReal.toReal_eq_toReal_iff'
    ((channelOutputPMF _ _).apply_ne_top _) ((PMF.uniformFintype _).apply_ne_top _)).mp ?_
  rw [toReal_channelOutputPMF_apply]
  simp_rw [PMF.uniformFintype_apply, ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    toReal_arcMarkPairChannel_apply_eq_rank hN hr, div_eq_mul_inv (b := (N.choose 2 : ℝ)),
    mul_left_comm ((N : ℝ)⁻¹), ← Finset.mul_sum, ← Finset.sum_mul,
    sum_rank_sub_c_eq_choose_two hr π v x]
  have hch_ne : (N.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (neZero_choose_two hN).ne
  rw [mul_left_comm (N.choose 2 : ℝ), mul_inv_cancel₀ hch_ne, mul_one, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_perm, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_mul, mul_inv, mul_inv]; ring

private lemma sum_negMulLog_ideal_eq {N : ℕ} (hN : 2 ≤ N) :
    ∑ k : Fin N, Real.negMulLog (((N - 1 - k.1 : ℕ) : ℝ) / (N.choose 2 : ℝ)) =
      pairTargetEntropy N * Real.log 2 := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hrev_nat : ∀ k : Fin N, N - 1 - k.1 = (Fin.revPerm k).1 := fun k ↦ by
    simp [Fin.revPerm, Fin.val_rev]; omega
  have hrev : ∑ k : Fin N, Real.negMulLog (((N - 1 - k.1 : ℕ) : ℝ) / (N.choose 2 : ℝ)) =
      ∑ k : Fin N, Real.negMulLog ((k.1 : ℝ) / (N.choose 2 : ℝ)) := by
    simp_rw [fun k : Fin N ↦ (by exact_mod_cast hrev_nat k :
      ((N - 1 - k.1 : ℕ) : ℝ) = ((Fin.revPerm k).1 : ℝ))]
    exact Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin N))
      (fun k : Fin N ↦ Real.negMulLog ((k.1 : ℝ) / (N.choose 2 : ℝ)))
  have hsplit : ∑ t ∈ Finset.range N, Real.negMulLog ((t : ℝ) / (N.choose 2 : ℝ)) =
      ∑ t ∈ Finset.Ico 1 N, Real.negMulLog ((t : ℝ) / (N.choose 2 : ℝ)) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega)]; simp
  rw [hrev, Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ Real.negMulLog ((t : ℝ) / (N.choose 2 : ℝ))),
    hsplit, pairTargetEntropy_def, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [Real.negMulLog_def, Real.logb]; field_simp [hlog2]

/-- Conditional Shannon entropy (in nats) of `arcMarkPairChannel N r c` for every input `c`. -/
theorem pmfShannonEntropyReal_arcMarkPairChannel {N r : ℕ} [NeZero N] [NeZero r]
    (hN : 2 ≤ N) (hr : IsCapOptimalShift N r) (c : ZMod N) :
    pmfShannonEntropyReal (arcMarkPairChannel N r c) =
      Real.log ((r : ℝ) * (N.factorial : ℝ)) + pairTargetEntropy N * Real.log 2 := by
  let M : ℝ := (r : ℝ) * (N.factorial : ℝ)
  have hMpos : 0 < M := mul_pos (Nat.cast_pos.mpr (NeZero.pos r))
    (Nat.cast_pos.mpr (Nat.factorial_pos N))
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
  have hslice : ∀ s : ZMod r × Equiv.Perm (Fin N),
      ∑ x : Fin N, Real.negMulLog ((arcMarkPairChannel N r c (x, s.1, s.2)).toReal) =
        Real.negMulLog M⁻¹ + M⁻¹ * (pairTargetEntropy N * Real.log 2) := fun ⟨v, π⟩ ↦ by
    let p : ℕ → ℝ := fun k ↦ ((N - 1 - k : ℕ) : ℝ) / (N.choose 2 : ℝ)
    let rk : Fin N → ℕ := fun x ↦ angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v) x
    let ρ : Fin N ≃ Fin N := Equiv.ofBijective
      (fun x : Fin N ↦ (⟨rk x, angleRank_lt π _ x⟩ : Fin N))
      (bijective_angleRank_targetAngle hr π c v)
    have hterm : ∀ x : Fin N, Real.negMulLog ((arcMarkPairChannel N r c (x, v, π)).toReal) =
        p (rk x) * Real.negMulLog M⁻¹ + M⁻¹ * Real.negMulLog (p (rk x)) := fun x ↦ by
      rw [toReal_arcMarkPairChannel_apply_eq_rank hN hr c x v π]; exact Real.negMulLog_mul _ _
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      show ∀ x : Fin N, rk x = (ρ x).1 from fun _ ↦ rfl]
    have hp1 : ∑ x : Fin N, p (ρ x).1 = 1 := by
      rw [Equiv.sum_comp ρ (fun k : Fin N ↦ p k.1)]; dsimp only [p]
      rw [← Finset.sum_div, ← Nat.cast_sum, sum_fin_sub_one_eq_choose_two,
        div_self (Nat.cast_ne_zero.mpr (neZero_choose_two hN).ne)]
    have hp2 : ∑ x : Fin N, Real.negMulLog (p (ρ x).1) = pairTargetEntropy N * Real.log 2 := by
      rw [Equiv.sum_comp ρ (fun k : Fin N ↦ Real.negMulLog (p k.1))]
      exact sum_negMulLog_ideal_eq hN
    rw [hp1, one_mul, hp2]
  simp_rw [hslice]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, Real.negMulLog_def, Real.log_inv, Nat.cast_mul]
  simp_rw [show (r : ℝ) * (N.factorial : ℝ) = M by rfl]; field_simp [hMpos.ne']

/-- Exact channel mutual information (Appendix E, `mydraft.tex`): under uniform code symbols,
`channelMutualInfo (PMF.uniformFintype (ZMod N)) (arcMarkPairChannel N r) = pairCapacityFormula N`.
-/
theorem channelMutualInfo_arcMarkPairChannel {N r : ℕ} [NeZero N] [NeZero r]
    (hN : 2 ≤ N) (hr : IsCapOptimalShift N r) :
    channelMutualInfo (PMF.uniformFintype (ZMod N)) (arcMarkPairChannel N r) =
      pairCapacityFormula N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hM0 : (0 : ℝ) < (r : ℝ) * (N.factorial : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos r)) (Nat.cast_pos.mpr (Nat.factorial_pos N))
  have hout : pmfShannonEntropyReal
      (channelOutputPMF (PMF.uniformFintype (ZMod N)) (arcMarkPairChannel N r)) =
      Real.log N + Real.log ((r : ℝ) * (N.factorial : ℝ)) := by
    rw [channelOutputPMF_uniform_arcMarkPairChannel hN hr,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, ZMod.card, Fintype.card_perm, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul hN0.ne' hM0.ne']
  have hcond : (∑ c : ZMod N, (PMF.uniformFintype (ZMod N) c).toReal *
      pmfShannonEntropyReal (arcMarkPairChannel N r c)) =
      Real.log ((r : ℝ) * (N.factorial : ℝ)) + pairTargetEntropy N * Real.log 2 := by
    simp_rw [pmfShannonEntropyReal_arcMarkPairChannel hN hr, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one, one_mul]
  rw [channelMutualInfo_def, hout, hcond, pairCapacityFormula_def, Real.logb]
  field_simp [hlog2.ne']; ring

end ChannelMutualInfo

section OperationalCapacityAchievability

private lemma measure_pi_singleton {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (v : ∀ i, α i) : Measure.pi μ {v} = ∏ i : ι, μ i {v i} := by
  classical
  rw [show ({v} : Set (∀ i, α i)) = Set.univ.pi (fun t ↦ {v t}) by ext w; simp [funext_iff],
    Measure.pi_pi]

/-- **Exact operational-to-channel error identity**: for `2 ≤ N`, any `r ≥ 1`, `φ = π / (2 * N)`,
any generator matrix `G`, and any penalty `f`, the sequential watermarking decoding error
`schemeErrProb` equals `avgBlockError` on `arcMarkPairChannel N r`. -/
theorem schemeErrProb_arcMarkWatermarkScheme_eq_avgBlockError {N r k n : ℕ}
    [NeZero N] [NeZero r] (hN : 2 ≤ N)
    (G : Matrix (Fin k) (Fin n) (ZMod N)) (f : ℝ → WithTop ℝ) :
    schemeErrProb
        (arcMarkWatermarkScheme N N r (Real.pi / (2 * N)) G f)
        (arcMarkSecretMeasure N r) (uniformPairMeasure N) pairTokenPMF =
      avgBlockError (arcMarkPairChannel N r)
        ⟨fun m ↦ arcMarkCodeword G (finPowTwoEquivBitVec k m),
          fun y ↦ arcMarkDecode (Real.pi / (2 * N)) G f
            (fun t ↦ (y t).1) (fun t ↦ ((y t).2.1, (y t).2.2))⟩ := by
  classical
  let φ : ℝ := Real.pi / (2 * (N : ℝ)); let scheme := arcMarkWatermarkScheme N N r φ G f
  let enc : Fin (2 ^ k) → Fin n → ZMod N :=
    fun m ↦ arcMarkCodeword G (finPowTwoEquivBitVec k m)
  let dec : (Fin n → Fin N × ZMod r × Equiv.Perm (Fin N)) → Fin (2 ^ k) :=
    fun y ↦ arcMarkDecode φ G f (fun t ↦ (y t).1) (fun t ↦ ((y t).2.1, (y t).2.2))
  let S_pi := Measure.pi (fun _ : Fin n ↦ arcMarkSecretMeasure N r)
  let Q_pi := Measure.pi (fun _ : Fin n ↦ uniformPairMeasure N)
  let R_pi := Measure.pi (fun _ : Fin n ↦ (volume : Measure unitInterval))
  have _ := nonempty_orderedPair hN; have _ := isProbabilityMeasure_uniformPairMeasure hN
  have hm_scheme := isMeasurableScheme_arcMarkWatermarkScheme N N r k n φ G f pairTokenPMF
  have hsamp_m := measurable_seqTokenSampler scheme pairTokenPMF hm_scheme
  let errSet : Set (Fin (2 ^ k) × (Fin n → arcMarkSecretSpace N r) ×
      (Fin n → OrderedPair N) × (Fin n → unitInterval)) :=
    {p | scheme.decoder (seqTokenSampler scheme p.1 p.2.1 (pairTokenPMF ∘ p.2.2.1) p.2.2.2)
      p.2.1 ≠ p.1}
  have herr_m : MeasurableSet errSet :=
    (MeasurableSet.of_discrete (s := {q : Fin (2 ^ k) × Fin (2 ^ k) | q.1 ≠ q.2})).preimage
      ((hm_scheme.measurable_decoder.comp
        (hsamp_m.prodMk (measurable_fst.comp measurable_snd))).prodMk measurable_fst)
  have herr_split : baseProbMeasure n (2 ^ k) (arcMarkSecretMeasure N r)
        (uniformPairMeasure N) errSet = ∑ m : Fin (2 ^ k), ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ *
          (S_pi.prod (Q_pi.prod R_pi)) {q | (m, q) ∈ errSet} := by
    rw [baseProbMeasure_def, Measure.prod_apply herr_m, lintegral_fintype]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ m (measurableSet_singleton m),
      PMF.uniformFintype_apply, Fintype.card_fin, mul_comm]; rfl
  have hrow_eq : ∀ m : Fin (2 ^ k),
      (S_pi.prod (Q_pi.prod R_pi)) {q | (m, q) ∈ errSet} =
        ∑ y_vec ∈ Finset.univ.filter (fun y ↦ dec y ≠ m),
          dmcExtend n (arcMarkPairChannel N r) (enc m) y_vec := fun m ↦ by
    let A : (Fin n → Fin N × ZMod r × Equiv.Perm (Fin N)) →
        Set ((Fin n → arcMarkSecretSpace N r) × (Fin n → OrderedPair N) ×
          (Fin n → unitInterval)) := fun y_vec ↦
      {q | seqTokenSampler scheme m q.1 (pairTokenPMF ∘ q.2.1) q.2.2 = (fun t ↦ (y_vec t).1) ∧
        q.1 = (fun t ↦ ((y_vec t).2 : arcMarkSecretSpace N r))}
    have hA_m : ∀ y_vec, MeasurableSet (A y_vec) := fun y_vec ↦
      ((measurableSet_singleton _).preimage (hsamp_m.comp
        (measurable_const.prodMk measurable_id))).inter ((measurableSet_singleton _).preimage
          measurable_fst)
    have hA_disj : Set.PairwiseDisjoint (Finset.univ.filter (fun y ↦ dec y ≠ m) :
        Set (Fin n → Fin N × ZMod r × Equiv.Perm (Fin N))) A :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨hx₁, hs₁⟩ ⟨hx₂, hs₂⟩ ↦ hne (funext fun t ↦
        Prod.ext (congrFun (hx₁.symm.trans hx₂) t) (congrFun (hs₁.symm.trans hs₂) t))
    have hunion : {q | (m, q) ∈ errSet} =
        ⋃ y_vec ∈ Finset.univ.filter (fun y ↦ dec y ≠ m), A y_vec := by
      ext q; simp only [errSet, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, exists_prop, A]
      refine ⟨fun hq ↦ ⟨fun t ↦ (seqTokenSampler scheme m q.1 (pairTokenPMF ∘ q.2.1) q.2.2 t,
        q.1 t), ?_, rfl, rfl⟩, fun ⟨y_vec, hy, hx, hs⟩ ↦ ?_⟩
      · change scheme.decoder _ q.1 ≠ m at hq; rwa [arcMarkWatermarkScheme_decoder] at hq
      · rwa [hx, hs, arcMarkWatermarkScheme_decoder]
    have hA_val : ∀ y_vec, (S_pi.prod (Q_pi.prod R_pi)) (A y_vec) =
        dmcExtend n (arcMarkPairChannel N r) (enc m) y_vec := fun y_vec ↦ by
      let x_vec : Fin n → Fin N := fun t ↦ (y_vec t).1
      let s_vec : Fin n → arcMarkSecretSpace N r := fun t ↦ (y_vec t).2
      rw [Measure.prod_apply (hA_m y_vec), lintegral_fintype]
      have hslice : ∀ s', s' ≠ s_vec → (Q_pi.prod R_pi) (Prod.mk s' ⁻¹' A y_vec) = 0 :=
        fun s' hne ↦ by rw [show Prod.mk s' ⁻¹' A y_vec = ∅ by ext; simp [A, s_vec, hne],
          measure_empty]
      rw [Finset.sum_eq_single s_vec (fun s' _ hs' ↦ by simp [hslice s' hs'])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hS_sing : S_pi {s_vec} = ∏ _ : Fin n, ((r : ℝ≥0∞) * (N.factorial : ℝ≥0∞))⁻¹ := by
        rw [measure_pi_singleton]; exact Finset.prod_congr rfl fun t _ ↦
          arcMarkSecretMeasure_singleton N r (s_vec t)
      have hpre_s : Prod.mk s_vec ⁻¹' A y_vec = {qr | seqTokenSampler scheme m s_vec
          (pairTokenPMF ∘ qr.1) qr.2 = x_vec} := by ext qr; exact and_iff_left rfl
      rw [hpre_s, Measure.prod_apply (hpre_s ▸ (hA_m y_vec).preimage measurable_prodMk_left),
        lintegral_fintype]
      have hR_eval : ∀ p_seq : Fin n → OrderedPair N,
          R_pi (Prod.mk p_seq ⁻¹' {qr | seqTokenSampler scheme m s_vec (pairTokenPMF ∘ qr.1)
            qr.2 = x_vec}) = ∏ t : Fin n, couplingCondPMF
              (arcMarkOptimalPlan N N r φ (s_vec t).2 (enc m t) (pairTokenPMF (p_seq t)))
              (arcMarkOptimalPlan_isCoupling N N r φ (s_vec t).2 (enc m t)
                (pairTokenPMF (p_seq t))) (s_vec t).1 (x_vec t) := fun p_seq ↦ by
        have hm_sam : Measurable (seqTokenSampler scheme m s_vec (pairTokenPMF ∘ p_seq)) :=
          hsamp_m.comp (measurable_const.prodMk
            (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        change R_pi (seqTokenSampler scheme m s_vec (pairTokenPMF ∘ p_seq) ⁻¹' {x_vec}) = _
        rw [← Measure.map_apply hm_sam (measurableSet_singleton x_vec), map_seqTokenSampler_pi,
          PMF.toMeasure_apply_singleton _ x_vec (measurableSet_singleton x_vec),
          seqTokenPMF_apply, seqTokenWeight_def]
        exact Finset.prod_congr rfl fun t _ ↦ by
          dsimp only [scheme]; rw [arcMarkWatermarkScheme_stepDist]; rfl
      have hQ_sing : ∀ p_seq : Fin n → OrderedPair N,
          Q_pi {p_seq} = ∏ _ : Fin n, (N.choose 2 : ℝ≥0∞)⁻¹ := fun p_seq ↦ by
        rw [measure_pi_singleton]; refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [uniformPairMeasure_eq_toMeasure hN,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.uniformFintype_apply, card_orderedPair]
      simp_rw [hR_eval, hQ_sing, ← Finset.prod_mul_distrib,
        ← Fintype.prod_sum (fun t (p : OrderedPair N) ↦ couplingCondPMF
          (arcMarkOptimalPlan N N r φ (s_vec t).2 (enc m t) (pairTokenPMF p))
          (arcMarkOptimalPlan_isCoupling N N r φ (s_vec t).2 (enc m t) (pairTokenPMF p))
          (s_vec t).1 (x_vec t) * (N.choose 2 : ℝ≥0∞)⁻¹),
        hS_sing, ← Finset.prod_mul_distrib, dmcExtend_apply, PMF.pi_apply]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      simp_rw [mul_comm _ ((N.choose 2 : ℝ≥0∞)⁻¹), ← Finset.mul_sum]
      rw [mul_comm _ ((r : ℝ≥0∞) * (N.factorial : ℝ≥0∞))⁻¹,
        arcMarkPairChannel_apply N r hN (enc m t) (y_vec t).1 (y_vec t).2.1 (y_vec t).2.2]
    rw [hunion, measure_biUnion_finset hA_disj fun y _ ↦ hA_m y]
    exact Finset.sum_congr rfl fun y _ ↦ hA_val y
  simp_rw [hrow_eq] at herr_split
  rw [schemeErrProb_def, Measure.real, herr_split,
    ENNReal.toReal_sum fun m _ ↦ ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp))
      (ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.apply_ne_top _ _),
    avgBlockError_def, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, codeWordError_def, ← Finset.sum_filter]

/-- **Theorem 4.3 (Unified capacity achievability)**: under `2 ≤ N` and `IsCapOptimalShift N r`,
every rate `0 ≤ R < watermarkOperationalCapacity (uniformPairMeasure N) pairTokenPMF` is achieved by
`arcMarkWatermarkScheme N N r (π / (2 * N)) (G n) (arcMarkLogPenalty (π - π / (2 * N)))`. -/
theorem arcMark_achieves_capacity_of_isCapOptimalShift {N r : ℕ} [NeZero N] [NeZero r]
    (hN : 2 ≤ N) (hr : IsCapOptimalShift N r)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < watermarkOperationalCapacity (uniformPairMeasure N) pairTokenPMF) :
    ∃ G : ∀ n : ℕ, Matrix (Fin ⌈(n : ℝ) * R⌉₊) (Fin n) (ZMod N),
      (∀ n : ℕ, 1 ≤ n → R ≤ (⌈(n : ℝ) * R⌉₊ : ℝ) / (n : ℝ)) ∧
      (∀ n : ℕ, IsDistortionFree
        (arcMarkWatermarkScheme N N r (Real.pi / (2 * N)) (G n)
          (arcMarkLogPenalty (Real.pi - Real.pi / (2 * N))))
        (arcMarkSecretMeasure N r)) ∧
      (∀ n : ℕ, IsMeasurableScheme
        (arcMarkWatermarkScheme N N r (Real.pi / (2 * N)) (G n)
          (arcMarkLogPenalty (Real.pi - Real.pi / (2 * N))))
        pairTokenPMF) ∧
      Filter.Tendsto (fun n : ℕ ↦ schemeErrProb
        (arcMarkWatermarkScheme N N r (Real.pi / (2 * N)) (G n)
          (arcMarkLogPenalty (Real.pi - Real.pi / (2 * N))))
        (arcMarkSecretMeasure N r) (uniformPairMeasure N) pairTokenPMF)
        Filter.atTop (nhds 0) := by
  have hR' : R < channelMutualInfo (PMF.uniformFintype (ZMod N)) (arcMarkPairChannel N r) := by
    rwa [channelMutualInfo_arcMarkPairChannel hN hr,
      ← watermarkOperationalCapacity_uniformPairMeasure N hN]
  obtain ⟨G, hG⟩ := exists_linearMLBlockCode_tendsto_zero (arcMarkPairChannel N r) hR0 hR'
  refine ⟨G, fun n hn ↦ (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
      (by rw [mul_comm]; exact Nat.le_ceil _),
    fun n ↦ isDistortionFree_arcMarkWatermarkScheme N N r _ n _ (G n) _,
    fun n ↦ isMeasurableScheme_arcMarkWatermarkScheme N N r _ n _ (G n) _ pairTokenPMF,
    squeeze_zero' (Filter.Eventually.of_forall fun n ↦ schemeErrProb_nonneg _ _ _ _)
      (Filter.Eventually.of_forall fun n ↦ ?_) hG⟩
  rw [schemeErrProb_arcMarkWatermarkScheme_eq_avgBlockError hN (G n)]
  exact avgBlockError_arcMarkDecode_le_linearMLBlockCode hN hr (G n)

/-- **Theorem 4.3 (even `N`)**: for `2 ≤ N` with `Even N`, `r = N`,
`φ = π / (2 * N)`, and `f = arcMarkLogPenalty (π - π / (2 * N))`, every rate strictly below
`watermarkOperationalCapacity` is achieved by `arcMarkWatermarkScheme`. -/
theorem arcMark_achieves_capacity_even {N : ℕ} [NeZero N] (hN : 2 ≤ N) (hNeven : Even N)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < watermarkOperationalCapacity (uniformPairMeasure N) pairTokenPMF) :
    ∃ G : ∀ n : ℕ, Matrix (Fin ⌈(n : ℝ) * R⌉₊) (Fin n) (ZMod N),
      (∀ n : ℕ, 1 ≤ n → R ≤ (⌈(n : ℝ) * R⌉₊ : ℝ) / (n : ℝ)) ∧
      (∀ n : ℕ, IsDistortionFree
        (arcMarkWatermarkScheme N N N (Real.pi / (2 * N)) (G n)
          (arcMarkLogPenalty (Real.pi - Real.pi / (2 * N))))
        (arcMarkSecretMeasure N N)) ∧
      (∀ n : ℕ, IsMeasurableScheme
        (arcMarkWatermarkScheme N N N (Real.pi / (2 * N)) (G n)
          (arcMarkLogPenalty (Real.pi - Real.pi / (2 * N))))
        pairTokenPMF) ∧
      Filter.Tendsto (fun n : ℕ ↦ schemeErrProb
        (arcMarkWatermarkScheme N N N (Real.pi / (2 * N)) (G n)
          (arcMarkLogPenalty (Real.pi - Real.pi / (2 * N))))
        (arcMarkSecretMeasure N N) (uniformPairMeasure N) pairTokenPMF)
        Filter.atTop (nhds 0) :=
  arcMark_achieves_capacity_of_isCapOptimalShift hN (isCapOptimalShift_self_of_even hNeven) hR0 hR

/-- `IsAchievableWatermarkRateFor` form of Theorem 4.3 for even `N` with `r = N`. -/
theorem isAchievableWatermarkRateFor_arcMark_even {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hNeven : Even N) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < watermarkOperationalCapacity (uniformPairMeasure N) pairTokenPMF) :
    IsAchievableWatermarkRateFor (arcMarkSecretSpace N N) (arcMarkSecretMeasure N N)
      (uniformPairMeasure N) pairTokenPMF R := by
  rw [isAchievableWatermarkRateFor_def]
  obtain ⟨G, hr, hd, hm, ht⟩ := arcMark_achieves_capacity_even hN hNeven hR0 hR
  exact ⟨hR0, inferInstance, fun n ↦ ⌈(n : ℝ) * R⌉₊, fun n ↦ arcMarkWatermarkScheme N N N
    (Real.pi / (2 * N)) (G n) (arcMarkLogPenalty (Real.pi - Real.pi / (2 * N))), hr, hd, hm, ht⟩

/-- **Repaired Theorem 4.3 (`r = 2 * N`, all `2 ≤ N`)**: replacing `r = N` with `r = 2 * N` yields
capacity achievability of `arcMarkWatermarkScheme` for every `2 ≤ N` (both even and odd). -/
theorem arcMark_achieves_capacity_double_r {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < watermarkOperationalCapacity (uniformPairMeasure N) pairTokenPMF) :
    ∃ G : ∀ n : ℕ, Matrix (Fin ⌈(n : ℝ) * R⌉₊) (Fin n) (ZMod N),
      (∀ n : ℕ, 1 ≤ n → R ≤ (⌈(n : ℝ) * R⌉₊ : ℝ) / (n : ℝ)) ∧
      (∀ n : ℕ, IsDistortionFree
        (arcMarkWatermarkScheme N N (2 * N) (Real.pi / (2 * N)) (G n)
          (arcMarkLogPenalty (Real.pi - Real.pi / (2 * N))))
        (arcMarkSecretMeasure N (2 * N))) ∧
      (∀ n : ℕ, IsMeasurableScheme
        (arcMarkWatermarkScheme N N (2 * N) (Real.pi / (2 * N)) (G n)
          (arcMarkLogPenalty (Real.pi - Real.pi / (2 * N))))
        pairTokenPMF) ∧
      Filter.Tendsto (fun n : ℕ ↦ schemeErrProb
        (arcMarkWatermarkScheme N N (2 * N) (Real.pi / (2 * N)) (G n)
          (arcMarkLogPenalty (Real.pi - Real.pi / (2 * N))))
        (arcMarkSecretMeasure N (2 * N)) (uniformPairMeasure N) pairTokenPMF)
        Filter.atTop (nhds 0) :=
  arcMark_achieves_capacity_of_isCapOptimalShift hN (isCapOptimalShift_two_mul N) hR0 hR

/-- `IsAchievableWatermarkRateFor` form of the repaired Theorem 4.3 (`r = 2 * N`, all `2 ≤ N`). -/
theorem isAchievableWatermarkRateFor_arcMark_double_r {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < watermarkOperationalCapacity (uniformPairMeasure N) pairTokenPMF) :
    IsAchievableWatermarkRateFor (arcMarkSecretSpace N (2 * N)) (arcMarkSecretMeasure N (2 * N))
      (uniformPairMeasure N) pairTokenPMF R := by
  rw [isAchievableWatermarkRateFor_def]
  obtain ⟨G, hr, hd, hm, ht⟩ := arcMark_achieves_capacity_double_r hN hR0 hR
  exact ⟨hR0, inferInstance, fun n ↦ ⌈(n : ℝ) * R⌉₊, fun n ↦ arcMarkWatermarkScheme N N (2 * N)
    (Real.pi / (2 * N)) (G n) (arcMarkLogPenalty (Real.pi - Real.pi / (2 * N))), hr, hd, hm, ht⟩

end OperationalCapacityAchievability

end Papers.arxiv_2602_07235

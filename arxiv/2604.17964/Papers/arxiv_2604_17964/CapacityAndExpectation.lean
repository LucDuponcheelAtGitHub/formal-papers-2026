module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesc Molina, Albert Guillen i Fabregas,
   "Mismatch Capacity under Stochastic Decoding", arXiv:2604.17964 (v1),
   https://arxiv.org/abs/2604.17964. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17964.ProbabilityBounds
public import Papers.arxiv_2604_17964.UniformIntegrability

/-!
# General Mismatch Capacity Formula, Observations, and Expectation Upper Bounds

Formalizes Theorem 3 (Eqs. (38)–(39)), Section 3
Observations 1–5 (matched capacity Eq. (51), `s = 1` tilting invariance, strong
converse equivalence via Han's `limsup`, `ε`-mismatch capacity, and generalized
decoding `f(q)`), Proposition 1, and the repaired Corollary 1 of Molina and Guillén i Fàbregas
(`arXiv:2604.17964v1`).

## Source correspondence

In `TIT_vsub.tex`:
- Theorem 3 (Eqs. (38)–(39)):
  `mismatchCapacity_converse_of_gt`–`thCM_converse`.
- Section 3 Obs. 1–5: `channelCapacity_eq_iSup_spectralInfInfo`–`mismatchCapacity_comp`.
- Proposition 1, Corollary 1:
  `ui_bddAbove_abs_mean`–`corExp_repaired_liminf_of_finite`.

## Formalization Notes

- Theorem 3 achievability requires `0 ≤ ⨆ P, spectralInfMismatchRate W q P` (`q ≡ 0`
  gives `⨆ P, I_q = ⊥` and error `1`).
- Section 3 Obs. 3 requires Han's `limsup` operator `spectralSupMismatchRateHan`.
- Corollary 1 is repaired with `liminf_{n→∞}` and explicit `IsNormMismatchUI`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_17964

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Common filter, `EReal`, and zero-metric probability helpers -/

section Helpers

private lemma isBoundedUnder_le_of_le {u : ℕ → ℝ} {C : ℝ} (hC : ∀ n, u n ≤ C) :
    IsBoundedUnder (· ≤ ·) atTop u := ⟨C, Eventually.of_forall (f := atTop) hC⟩

private lemma isBoundedUnder_ge_of_le {u : ℕ → ℝ} {c : ℝ} (hc : ∀ n, c ≤ u n) :
    IsBoundedUnder (· ≥ ·) atTop u := ⟨c, Eventually.of_forall (f := atTop) hc⟩

private lemma limsup_le_of_le_add_tendsto {u v w : ℕ → ℝ}
    (hu0 : ∀ n, 0 ≤ u n) (hv1 : ∀ n, v n ≤ 1)
    (hle : ∀ᶠ n in atTop, u n ≤ v n + w n) (hw : Tendsto w atTop (𝓝 0)) :
    Filter.limsup u atTop ≤ Filter.limsup v atTop := by
  have hbu_v := isBoundedUnder_le_of_le hv1
  have hge_u := isBoundedUnder_ge_of_le hu0
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_v : ∀ᶠ n in atTop, v n ≤ Filter.limsup v atTop + ε / 2 := by
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop, Filter.limsup v atTop + ε / 2 < v n :=
      (Filter.not_eventually.mp hnot).mono fun _ h ↦ not_le.mp h
    linarith [Filter.le_limsup_of_frequently_le (hfreq.mono fun _ h ↦ h.le) hbu_v]
  exact Filter.limsup_le_of_le hge_u.isCoboundedUnder_le
    ((hle.and (hev_v.and (hw.eventually (Iic_mem_nhds (half_pos hε))))).mono
      fun _ ⟨h1, h2, h3⟩ ↦ by linarith)

private lemma liminf_ge_of_eventually_le_tendsto {u l : ℕ → ℝ} {L : ℝ}
    (hC : IsBoundedUnder (· ≤ ·) atTop u) (hl : Tendsto l atTop (𝓝 L))
    (hle : ∀ᶠ n in atTop, l n ≤ u n) :
    L ≤ Filter.liminf u atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_l := hl.eventually (Ioi_mem_nhds (sub_lt_self L hε))
  linarith [Filter.le_liminf_of_le hC.isCoboundedUnder_ge
    ((hev_l.and hle).mono fun _ ⟨h1, h2⟩ ↦ h1.le.trans h2)]

private lemma ereal_le_liminf_of_eventually {u : ℕ → EReal} {a : EReal}
    (h : ∀ᶠ n in atTop, a ≤ u n) : a ≤ Filter.liminf u atTop :=
  Filter.le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩ h

private lemma ereal_le_of_forall_lt_le {a b : EReal}
    (h : ∀ r : ℝ, (r : EReal) < a → (r : EReal) ≤ b) : a ≤ b := by
  by_contra hlt
  obtain ⟨r, hbr, hra⟩ := EReal.exists_between_coe_real (not_le.mp hlt)
  exact not_lt_of_ge (h r hra) hbr

private lemma ereal_nonneg_of_forall_neg_le {a : EReal}
    (h : ∀ α : ℝ, α < 0 → (α : EReal) ≤ a) : (0 : EReal) ≤ a :=
  ereal_le_of_forall_lt_le fun r hr ↦ h r (EReal.coe_lt_coe_iff.mp hr)

private lemma inputDistSeq_isEmpty_of_isEmpty {X : Type*} [IsEmpty X] :
    IsEmpty (InputDistSeq X) :=
  ⟨fun P ↦ by obtain ⟨x, _⟩ := (P 1).support_nonempty; exact isEmptyElim (x ⟨0, Nat.one_pos⟩)⟩

private lemma stochCode_false_of_isEmpty {X : Type*} [IsEmpty X]
    {M : ℕ → ℕ} (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n)) : False :=
  isEmptyElim ((C 1).encoder ⟨0, hM 1⟩ ⟨0, Nat.one_pos⟩)

private lemma pmf_outer_ne_top {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [PMF.toOuterMeasure_apply]
    exact (tsum_le_tsum fun x ↦ Set.indicator_le_self _ _ x).trans_eq μ.tsum_coe)

private lemma tsum_pmf_toReal_eq_one {α : Type*} (μ : PMF α) :
    (∑' x : α, (μ x).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x ↦ μ.apply_ne_top x), μ.tsum_coe, ENNReal.toReal_one]

private lemma channelJointPMF_toOuterMeasure_eq {α β : Type*} (P : PMF α)
    (W : DiscreteChannel α β) (S : α → β → Prop) :
    (channelJointPMF P W).toOuterMeasure {z | S z.1 z.2} =
      ∑' x : α, P x * (W x).toOuterMeasure {y | S x y} := by
  rw [PMF.toOuterMeasure_apply, tsum_prod']
  refine tsum_congr fun x ↦ ?_
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y ↦ by by_cases h : S x y <;> simp [h, channelJointPMF_apply]

private lemma tsum_pmf_toReal_mul_ite {α : Type*} (μ : PMF α)
    (p : α → Prop) [DecidablePred p] (c : ℝ) :
    (∑' z : α, (μ z).toReal * (if p z then c else 0)) =
      c * (μ.toOuterMeasure {z | p z}).toReal := by
  have hpt : ∀ z : α, (μ z).toReal * (if p z then c else 0) =
      c * ({z | p z}.indicator (⇑μ) z).toReal := fun z ↦ by
    by_cases hz : p z <;> simp [Set.mem_ofPred_eq, hz, mul_comm]
  simp_rw [hpt, tsum_mul_left, PMF.toOuterMeasure_apply]
  rw [← ENNReal.tsum_toReal_eq fun z ↦
    ne_top_of_le_ne_top (μ.apply_ne_top z) (Set.indicator_le_self _ _ z)]

private lemma summable_pmf_mul_of_le {α : Type*} (μ : PMF α) {g h : α → ℝ}
    (hg0 : ∀ z, 0 ≤ g z) (hgh : ∀ z, g z ≤ h z)
    (hs : Summable (fun z ↦ (μ z).toReal * h z)) :
    Summable (fun z ↦ (μ z).toReal * g z) :=
  Summable.of_nonneg_of_le (fun z ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 z))
    (fun z ↦ mul_le_mul_of_nonneg_left (hgh z) ENNReal.toReal_nonneg) hs

private lemma summable_pmf_mul_ite_of_nonneg {α : Type*} (μ : PMF α) (p : α → Prop)
    [DecidablePred p] {f : α → ℝ} (hf0 : ∀ z, 0 ≤ f z)
    (hs : Summable (fun z ↦ (μ z).toReal * f z)) :
    Summable (fun z ↦ (μ z).toReal * (if p z then f z else 0)) :=
  summable_pmf_mul_of_le μ (fun z ↦ by split_ifs <;> [exact hf0 z; rfl])
    (fun z ↦ by split_ifs <;> [rfl; exact hf0 z]) hs

private lemma probLt_le_probLe {α : Type*} (μ : PMF α) (f : α → EReal) (r : ℝ) :
    probLt μ f r ≤ probLe μ f r := by
  rw [probLt_def, probLe_def]
  exact toReal_toOuterMeasure_mono fun _ hx ↦ le_of_lt (Set.mem_ofPred_eq.mp hx)

private lemma probLe_le_one_sub_probGe_of_lt {α : Type*} (μ : PMF α) (f : α → EReal)
    {r₁ r₂ : ℝ} (hr : r₁ < r₂) : probLe μ f r₁ ≤ 1 - probGe μ f r₂ := by
  have hlt : probLe μ f r₁ ≤ probLt μ f r₂ := by
    rw [probLe_def, probLt_def]
    exact toReal_toOuterMeasure_mono fun _ hx ↦
      lt_of_le_of_lt (Set.mem_ofPred_eq.mp hx) (EReal.coe_lt_coe_iff.mpr hr)
  linarith [probLt_add_probGe μ f r₂]

private lemma rate_exp_ceil_bounds {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    0 < Nat.ceil (Real.exp ((n : ℝ) * R)) ∧
      (1 ≤ n → R ≤ codeRate n (Nat.ceil (Real.exp ((n : ℝ) * R))) ∧
        codeRate n (Nat.ceil (Real.exp ((n : ℝ) * R))) ≤ R + (n : ℝ)⁻¹ * Real.log 2) := by
  have hpos : 0 < Real.exp ((n : ℝ) * R) := Real.exp_pos _
  refine ⟨Nat.ceil_pos.mpr hpos, fun hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hceil_le : (Nat.ceil (Real.exp ((n : ℝ) * R)) : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
    linarith [Nat.ceil_lt_add_one hpos.le, Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hR)]
  constructor
  · have hlog := Real.log_le_log hpos (Nat.le_ceil _)
    rw [Real.log_exp] at hlog; rw [codeRate_def, le_inv_mul_iff₀ hn_pos]; linarith
  · have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.ceil_pos.mpr hpos)) hceil_le
    rw [Real.log_mul (by norm_num) hpos.ne', Real.log_exp] at hlog
    rw [codeRate_def]
    refine (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, add_comm]

private lemma tendsto_inv_nat_mul_const (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * c) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const c

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop : Tendsto Nat.cast atTop (atTop : Filter ℝ)).atTop_add
      tendsto_const_nhds)

private lemma tendsto_exp_neg_mul_rate {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * γ)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (Filter.Tendsto.atBot_mul_const hγ
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))

private lemma exists_code_seq_of_feinstein {X Y : Type*} (P : InputDistSeq X)
    (W : ChannelSeq X Y) (f : ∀ n, ((Fin n → X) × (Fin n → Y)) → EReal)
    (Code : ℕ → ℕ → Type*) (err : ∀ n M, 0 < M → Code n M → ℝ)
    (default0 : ∀ M, 0 < M → Code 0 M)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) {R r : ℝ} (hR : 0 ≤ R) (hRr : R < r)
    (hcode : ∀ n ≥ 1, ∀ M (hM : 0 < M), ∀ γ > 0, ∃ c : Code n M,
      err n M hM c ≤ probLe (channelJointPMF (P n) (W n)) (f n) (codeRate n M + δ n + γ) +
        Real.exp (-(n : ℝ) * γ)) :
    ∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (c : ∀ n, Code n (M n)),
      (∀ n ≥ 1, R ≤ codeRate n (M n)) ∧
      (∀ᶠ n in atTop, err n (M n) (hM n) (c n) ≤
        probLe (channelJointPMF (P n) (W n)) (f n) r + Real.exp (-(n : ℝ) * ((r - R) / 3))) := by
  set γ : ℝ := (r - R) / 3
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let M : ℕ → ℕ := fun n ↦ Nat.ceil (Real.exp ((n : ℝ) * R))
  have hM : ∀ n, 0 < M n := fun n ↦ (rate_exp_ceil_bounds hR n).1
  have hC_ex : ∀ n ≥ 1, ∃ c : Code n (M n),
      err n (M n) (hM n) c ≤
        probLe (channelJointPMF (P n) (W n)) (f n) (codeRate n (M n) + δ n + γ) +
          Real.exp (-(n : ℝ) * γ) := fun n hn ↦ hcode n hn (M n) (hM n) γ hγ
  let c : ∀ n, Code n (M n)
    | 0 => default0 (M 0) (hM 0)
    | n + 1 => (hC_ex (n + 1) (Nat.succ_pos n)).choose
  have hsum : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log 2 + δ n) atTop (𝓝 0) := by
    simpa using (tendsto_inv_nat_mul_const (Real.log 2)).add hδ
  refine ⟨M, hM, c, fun n hn ↦ ((rate_exp_ceil_bounds hR n).2 hn).1, ?_⟩
  refine ((eventually_ge_atTop 1).and (hsum.eventually (Iic_mem_nhds hγ))).mono ?_
  rintro n ⟨hn, hsm⟩
  rcases n with _ | k
  · exact absurd hn (by decide)
  · have hpe := (hC_ex (k + 1) (Nat.succ_pos k)).choose_spec
    have hup := ((rate_exp_ceil_bounds hR (k + 1)).2 (Nat.succ_pos k)).2
    change codeRate (k + 1) (M (k + 1)) ≤ R + ((k + 1 : ℕ) : ℝ)⁻¹ * Real.log 2 at hup
    exact hpe.trans (add_le_add (probLe_mono (by dsimp [γ] at hsm ⊢; linarith)) le_rfl)

private lemma normMismatchDensity_of_zero {X Y : Type*} (q : MetricSeq X Y) (P : InputDistSeq X)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → X} {y : Fin n → Y} (hq : q n x y = 0) :
    normMismatchDensity q P n (x, y) = ⊥ := by
  rw [normMismatchDensity_def, mismatchedInfoDensity_def, hq]
  simp only [ENNReal.coe_zero, ENNReal.zero_div, ENNReal.log_zero]
  exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hn)))

private def zeroProb {X Y : Type*} (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (n : ℕ) (x : Fin n → X) : ℝ :=
  ((W n x).toOuterMeasure {y | q n x y = 0}).toReal

private lemma zeroProb_le_one {X Y : Type*} (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (n : ℕ) (x : Fin n → X) : zeroProb W q n x ≤ 1 := by
  rw [zeroProb]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, PMF.toOuterMeasure_apply]
  exact (tsum_le_tsum fun y ↦ Set.indicator_le_self _ _ y).trans_eq (W n x).tsum_coe

private lemma stochErrorProb_single_eq_zeroProb {X Y : Type*} (W : ChannelSeq X Y)
    (q : MetricSeq X Y) (n : ℕ) (x : Fin n → X) :
    stochErrorProb (W n) (q n) Nat.one_pos (fun _ : Fin 1 ↦ x) = zeroProb W q n x := by
  rw [stochErrorProb_eq_tsum, zeroProb, PMF.toOuterMeasure_apply]
  simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  congr 1; refine tsum_congr fun y ↦ ?_
  rw [stochDecoderProb_def, stochDecoderDenom_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  by_cases hq : q n x y = 0
  · simp [hq]
  · rw [ENNReal.div_self (by exact_mod_cast hq) ENNReal.coe_ne_top, tsub_self, mul_zero,
      Set.indicator_of_notMem (by simpa [Set.mem_ofPred_eq] using hq)]

private lemma probLe_pure_neg_eq_zeroProb {X Y : Type*} (W : ChannelSeq X Y) (q : MetricSeq X Y)
    {n : ℕ} (hn : 1 ≤ n) (x₀ : ∀ k, Fin k → X) {α : ℝ} (hα : α < 0) :
    probLe (channelJointPMF (PMF.pure (x₀ n)) (W n))
        (normMismatchDensity q (fun k ↦ PMF.pure (x₀ k)) n) α =
      zeroProb W q n (x₀ n) := by
  classical
  rw [probLe_def, zeroProb, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  congr 1; rw [tsum_prod', tsum_eq_single (x₀ n) (fun x' hx' ↦ tsum_eq_zero_iff.mpr fun y ↦ by
    simp [Set.indicator_apply, channelJointPMF_apply, PMF.pure_apply, hx'])]
  refine tsum_congr fun y ↦ ?_
  have hden : mismatchedDenom (PMF.pure (x₀ n)) (q n) y = (q n (x₀ n) y : ℝ≥0∞) := by
    rw [mismatchedDenom_def, tsum_eq_single (x₀ n) fun x' hx' ↦ by simp [PMF.pure_apply, hx']]
    simp
  by_cases hq : q n (x₀ n) y = 0
  · simp [normMismatchDensity_of_zero q (fun k ↦ PMF.pure (x₀ k)) hn hq, hq,
      channelJointPMF_apply]
  · have hdens : normMismatchDensity q (fun k ↦ PMF.pure (x₀ k)) n (x₀ n, y) = 0 := by
      rw [normMismatchDensity_def, mismatchedInfoDensity_def, hden]
      simp [ENNReal.div_self (by exact_mod_cast hq : (q n (x₀ n) y : ℝ≥0∞) ≠ 0)
        ENNReal.coe_ne_top]
    have hnot : ¬ normMismatchDensity q (fun k ↦ PMF.pure (x₀ k)) n (x₀ n, y) ≤ (α : EReal) := by
      rw [hdens]; exact not_le.mpr (EReal.coe_lt_coe_iff.mpr hα)
    simp [Set.indicator_of_notMem, hnot, hq]

private def minZeroProb {X Y : Type*} (W : ChannelSeq X Y) (q : MetricSeq X Y) (n : ℕ) : ℝ :=
  sInf (Set.range fun x : Fin n → X ↦ zeroProb W q n x)

private lemma minZeroProb_nonneg {X Y : Type*} [Nonempty X] (W : ChannelSeq X Y)
    (q : MetricSeq X Y) (n : ℕ) : 0 ≤ minZeroProb W q n :=
  le_csInf (Set.range_nonempty _) fun _ ⟨_, hx⟩ ↦ hx ▸ ENNReal.toReal_nonneg

private lemma minZeroProb_le_zeroProb {X Y : Type*} (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (n : ℕ) (x : Fin n → X) : minZeroProb W q n ≤ zeroProb W q n x :=
  csInf_le ⟨0, fun _ ⟨_, hx'⟩ ↦ hx' ▸ ENNReal.toReal_nonneg⟩ ⟨x, rfl⟩

private lemma minZeroProb_le_one {X Y : Type*} [Nonempty X] (W : ChannelSeq X Y)
    (q : MetricSeq X Y) (n : ℕ) : minZeroProb W q n ≤ 1 :=
  (minZeroProb_le_zeroProb W q n (Classical.arbitrary _)).trans (zeroProb_le_one W q n _)

private lemma minZeroProb_le_probLe_of_zero_bot {X Y : Type*} [Nonempty X] (W : ChannelSeq X Y)
    (q : MetricSeq X Y) {n : ℕ} (P : PMF (Fin n → X))
    (f : (Fin n → X) × (Fin n → Y) → EReal)
    (hf : ∀ x y, q n x y = 0 → f (x, y) = ⊥) (α : ℝ) :
    minZeroProb W q n ≤ probLe (channelJointPMF P (W n)) f α := by
  rw [probLe_def]
  have h1 : ENNReal.ofReal (minZeroProb W q n) ≤
      (channelJointPMF P (W n)).toOuterMeasure {z | q n z.1 z.2 = 0} := by
    rw [channelJointPMF_toOuterMeasure_eq P (W n) (fun x y ↦ q n x y = 0)]
    calc ENNReal.ofReal (minZeroProb W q n)
        = ∑' x : Fin n → X, P x * ENNReal.ofReal (minZeroProb W q n) := by
          rw [ENNReal.tsum_mul_right, P.tsum_coe, one_mul]
      _ ≤ ∑' x : Fin n → X, P x * (W n x).toOuterMeasure {y | q n x y = 0} := by
          refine tsum_le_tsum fun x ↦ mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← ENNReal.ofReal_toReal (pmf_outer_ne_top (W n x) _)]
          exact ENNReal.ofReal_le_ofReal (minZeroProb_le_zeroProb W q n x)
  simpa [ENNReal.toReal_ofReal (minZeroProb_nonneg W q n)] using
    ENNReal.toReal_mono (pmf_outer_ne_top (channelJointPMF P (W n)) _)
      (h1.trans ((channelJointPMF P (W n)).toOuterMeasure.mono fun ⟨x, y⟩ hq ↦ by
        simp [hf x y (Set.mem_ofPred_eq.mp hq)]))

private lemma minZeroProb_le_stochErrorProb {X Y : Type*} [Nonempty X] (W : ChannelSeq X Y)
    (q : MetricSeq X Y) (n : ℕ) {M : ℕ} (hM : 0 < M) (enc : Fin M → (Fin n → X)) :
    minZeroProb W q n ≤ stochErrorProb (W n) (q n) hM enc := by
  rw [stochErrorProb_eq_tsum]
  have hrow : ∀ m : Fin M, ENNReal.ofReal (minZeroProb W q n) ≤
      ∑' y : Fin n → Y, W n (enc m) y * (1 - stochDecoderProb (q n) enc m y) := fun m ↦ by
    have h1 : ENNReal.ofReal (minZeroProb W q n) ≤
        (W n (enc m)).toOuterMeasure {y | q n (enc m) y = 0} := by
      rw [← ENNReal.ofReal_toReal (pmf_outer_ne_top (W n (enc m)) _)]
      exact ENNReal.ofReal_le_ofReal (minZeroProb_le_zeroProb W q n (enc m))
    refine h1.trans (PMF.toOuterMeasure_apply _ _ ▸ tsum_le_tsum fun y ↦ ?_)
    by_cases hq : q n (enc m) y = 0 <;> simp [hq, stochDecoderProb_eq_zero_of_metric_zero]
  have hinv := ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)
  have htop : (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M,
      ∑' y : Fin n → Y, W n (enc m) y * (1 - stochDecoderProb (q n) enc m y) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦
        (tsum_le_tsum fun _ ↦ mul_le_of_le_one_right zero_le tsub_le_self).trans_eq
          (W n (enc m)).tsum_coe) zero_le).trans_eq (by simp [hinv])
  have hsum : ENNReal.ofReal (minZeroProb W q n) ≤ (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M,
      ∑' y : Fin n → Y, W n (enc m) y * (1 - stochDecoderProb (q n) enc m y) :=
    le_trans (by simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hinv])
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hrow m) zero_le)
  simpa [ENNReal.toReal_ofReal (minZeroProb_nonneg W q n)] using ENNReal.toReal_mono htop hsum

private lemma caseA_eq_bot_of_lt_limsup {X Y : Type*} [Nonempty X] (W : ChannelSeq X Y)
    (q : MetricSeq X Y) {ε : ℝ} (hε : ε < Filter.limsup (minZeroProb W q) atTop) :
    (∀ P : InputDistSeq X, epsSpectralInfMismatchRate ε W q P = ⊥) ∧
      epsMismatchCapacity ε W q = ⊥ := by
  set δ := (ε + Filter.limsup (minZeroProb W q) atTop) / 2
  have hfreq : ∃ᶠ n in atTop, δ ≤ minZeroProb W q n :=
    frequently_le_of_lt_limsup (minZeroProb_nonneg W q) (by dsimp [δ]; linarith)
  have hεδ : ε < δ := by dsimp [δ]; linarith
  refine ⟨fun P ↦ ?_, ?_⟩
  · rw [epsSpectralInfMismatchRate_def, epsPliminf_def, show {α : ℝ |
        Filter.limsup (fun n ↦ probLe (channelJointPMF (P n) (W n))
          (normMismatchDensity q P n) α) atTop ≤ ε} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun α hmem ↦ by
        rw [Set.mem_ofPred_eq] at hmem
        have hfreq' := (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ ↦
          hn.trans (minZeroProb_le_probLe_of_zero_bot W q (P n) (normMismatchDensity q P n)
            (fun _ _ hq ↦ normMismatchDensity_of_zero q P hn1 hq) α)
        linarith [Filter.le_limsup_of_frequently_le hfreq'
          (isBoundedUnder_le_of_le fun n ↦ probLe_le_one _ _ _)], Set.image_empty, sSup_empty]
  · rw [epsMismatchCapacity_def, show {R : ℝ | IsEpsStochAchievableRate ε W q R} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun R h ↦ by
        rw [Set.mem_ofPred_eq, isEpsStochAchievableRate_def] at h
        rcases h with ⟨_, M, hM, C, _, hsup⟩
        have hfreq' := hfreq.mono fun n hn ↦
          hn.trans (minZeroProb_le_stochErrorProb W q n (hM n) (C n).encoder)
        linarith [Filter.le_limsup_of_frequently_le hfreq'
          (isBoundedUnder_le_of_le fun n ↦ stochErrorProb_le_one _ _ _ _)],
      Set.image_empty, sSup_empty]

private lemma caseB_exists_zero_rate_of_limsup_le {X Y : Type*} [Nonempty X] (W : ChannelSeq X Y)
    (q : MetricSeq X Y) {ε : ℝ} (hsup : Filter.limsup (minZeroProb W q) atTop ≤ ε) :
    ∃ x₀ : ∀ n, Fin n → X,
      Filter.limsup (fun n ↦ zeroProb W q n (x₀ n)) atTop ≤ ε ∧
      IsEpsStochAchievableRate ε W q 0 ∧
      (0 : EReal) ≤ epsSpectralInfMismatchRate ε W q (fun n ↦ PMF.pure (x₀ n)) := by
  have hpick : ∀ n : ℕ, ∃ x : Fin n → X,
      zeroProb W q n x ≤ minZeroProb W q n + ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hlt : minZeroProb W q n < minZeroProb W q n + ((n : ℝ) + 1)⁻¹ :=
      lt_add_of_pos_right _ (inv_pos.mpr (by positivity))
    rw [minZeroProb, csInf_lt_iff ⟨0, by rintro _ ⟨_, rfl⟩; exact ENNReal.toReal_nonneg⟩
      (Set.range_nonempty _)] at hlt
    rcases hlt with ⟨_, ⟨x, rfl⟩, hx⟩; exact ⟨x, hx.le⟩
  choose x₀ hx₀ using hpick
  have hsup_x₀ : Filter.limsup (fun n ↦ zeroProb W q n (x₀ n)) atTop ≤ ε :=
    (limsup_le_of_le_add_tendsto (fun n ↦ ENNReal.toReal_nonneg)
      (minZeroProb_le_one W q) (Eventually.of_forall hx₀) tendsto_inv_nat_add_one).trans hsup
  refine ⟨x₀, hsup_x₀, ?_, ?_⟩
  · rw [isEpsStochAchievableRate_def]
    refine ⟨le_rfl, fun _ ↦ 1, fun _ ↦ Nat.one_pos, fun n ↦ ⟨fun _ ↦ x₀ n⟩, ?_, ?_⟩
    · have h0 : ∀ n, (codeRate n 1 : EReal) = 0 := fun n ↦ by simp [codeRate_def]
      simp_rw [h0, Filter.liminf_const]; exact le_rfl
    · simpa only [stochErrorProb_single_eq_zeroProb] using hsup_x₀
  · refine ereal_nonneg_of_forall_neg_le fun α hα ↦ ?_
    rw [epsSpectralInfMismatchRate_def, epsPliminf_def]
    refine le_sSup ⟨α, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, Filter.limsup_congr ((eventually_ge_atTop 1).mono fun n hn ↦
      probLe_pure_neg_eq_zeroProb W q hn x₀ hα)]
    exact hsup_x₀

private lemma stoch_converse_gt_of_lt_liminf {X Y : Type*} (ε : ℝ) (W : ChannelSeq X Y)
    (q : MetricSeq X Y) {M : ℕ → ℕ} (hM : ∀ n, 0 < M n)
    (C : ∀ n, StochasticCode X n (M n))
    (hgt : (⨆ P : InputDistSeq X, epsSpectralInfMismatchRate ε W q P) <
      Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop) :
    ε < Filter.limsup (fun n ↦ stochErrorProb (W n) (q n) (hM n) (C n).encoder) atTop := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact False.elim (stochCode_false_of_isEmpty hM C)
  obtain ⟨r, hir, hr_lim⟩ := EReal.exists_between_coe_real hgt
  obtain ⟨r', hrr', hr'_lim⟩ := EReal.exists_between_coe_real hr_lim
  set γ : ℝ := r' - r
  have hγ : 0 < γ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hrr')
  let P : InputDistSeq X := fun n ↦ codebookPMF (hM n) (C n).encoder
  have hP_lt := lt_of_le_of_lt (le_iSup (fun P' ↦ epsSpectralInfMismatchRate ε W q P') P) hir
  rw [epsSpectralInfMismatchRate_def] at hP_lt
  obtain ⟨δ, hδ, hfreq⟩ := frequently_probLe_gt_of_epsPliminf_lt_coe _ _ hP_lt
  have hev_rate := (Filter.eventually_lt_of_lt_liminf hr'_lim).mono fun _ hn ↦
    EReal.coe_lt_coe_iff.mp hn
  have hev_exp : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * γ) < (δ - ε) / 2 :=
    (tendsto_exp_neg_mul_rate hγ).eventually (Iio_mem_nhds (half_pos (sub_pos.mpr hδ)))
  have hfreq_pe : ∃ᶠ n in atTop,
      (δ + ε) / 2 ≤ stochErrorProb (W n) (q n) (hM n) (C n).encoder := by
    refine (hfreq.and_eventually ((eventually_ge_atTop 1).and (hev_rate.and hev_exp))).mono ?_
    rintro n ⟨hprob, hn1, hrate, hexp⟩
    have hconv := pe_converse_of_eq hn1 (hM n) (C n) W q P rfl hγ
    have hmono := probLe_mono (μ := channelJointPMF (P n) (W n)) (f := normMismatchDensity q P n)
      (by dsimp [γ]; linarith : r ≤ codeRate n (M n) - γ)
    linarith
  linarith [Filter.le_limsup_of_frequently_le hfreq_pe
    (isBoundedUnder_le_of_le fun n ↦ stochErrorProb_le_one _ _ _ _)]

private lemma epsMismatchCapacity_le_iSup_aux {X Y : Type*} (ε : ℝ) (W : ChannelSeq X Y)
    (q : MetricSeq X Y) :
    epsMismatchCapacity ε W q ≤ ⨆ P : InputDistSeq X, epsSpectralInfMismatchRate ε W q P := by
  rw [epsMismatchCapacity_def]
  refine sSup_le ?_
  rintro _ ⟨R, hach, rfl⟩
  rw [Set.mem_ofPred_eq, isEpsStochAchievableRate_def] at hach
  rcases hach with ⟨_, M, hM, C, hR, hsup⟩
  by_contra hlt
  linarith [stoch_converse_gt_of_lt_liminf ε W q hM C ((lt_of_not_ge hlt).trans_le hR)]

private lemma isEpsStochAchievableRate_of_lt_epsSpectralInf_aux {X Y : Type*} {ε : ℝ}
    (W : ChannelSeq X Y) (q : MetricSeq X Y) (P : InputDistSeq X) {R : ℝ} (hR : 0 ≤ R)
    (hRI : (R : EReal) < epsSpectralInfMismatchRate ε W q P) :
    IsEpsStochAchievableRate ε W q R := by
  obtain ⟨r, hRr, hrI⟩ := EReal.exists_between_coe_real hRI
  rw [epsSpectralInfMismatchRate_def] at hrI
  obtain ⟨M, hM, C, hrate, herr_bd⟩ := exists_code_seq_of_feinstein P W
    (normMismatchDensity q P) (fun n M ↦ StochasticCode X n M)
    (fun n M hM C ↦ stochErrorProb (W n) (q n) hM C.encoder)
    (fun _ _ ↦ ⟨fun _ i ↦ False.elim (Nat.not_lt_zero _ (by omega : i.1 < 0))⟩)
    (fun _ ↦ 0) tendsto_const_nhds hR (EReal.coe_lt_coe_iff.mp hRr)
    (fun n hn _ hMn _ hγ ↦ by simpa using exists_code_pe_achiev hn hMn P W q hγ)
  rw [isEpsStochAchievableRate_def]
  refine ⟨hR, M, hM, C, ereal_le_liminf_of_eventually ((eventually_ge_atTop 1).mono fun n hn ↦
    EReal.coe_le_coe_iff.mpr (hrate n hn)), ?_⟩
  exact (limsup_le_of_le_add_tendsto (fun n ↦ stochErrorProb_nonneg _ _ _ _)
    (fun n ↦ probLe_le_one _ _ _) herr_bd
    (tendsto_exp_neg_mul_rate (by linarith [EReal.coe_lt_coe_iff.mp hRr]))).trans
    (limsup_probLe_le_of_coe_lt_epsPliminf _ _ hrI)

private lemma epsMismatchCapacity_eq_iSup_aux {X Y : Type*} (ε : ℝ) (W : ChannelSeq X Y)
    (q : MetricSeq X Y) :
    epsMismatchCapacity ε W q = ⨆ P : InputDistSeq X, epsSpectralInfMismatchRate ε W q P := by
  refine le_antisymm (epsMismatchCapacity_le_iSup_aux ε W q) ?_
  rcases isEmpty_or_nonempty X with _ | _
  · have hempty : IsEmpty (InputDistSeq X) := inputDistSeq_isEmpty_of_isEmpty
    rw [iSup_of_empty]; exact bot_le
  by_cases hε0 : ε < 0
  · have hbot : ∀ P : InputDistSeq X, epsSpectralInfMismatchRate ε W q P = ⊥ := fun P ↦ by
      rw [epsSpectralInfMismatchRate_def, epsPliminf_def, show {α : ℝ |
          Filter.limsup (fun n ↦ probLe (channelJointPMF (P n) (W n))
            (normMismatchDensity q P n) α) atTop ≤ ε} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun α hmem ↦ by
          rw [Set.mem_ofPred_eq] at hmem
          linarith [limsup_nonneg_of_nonneg
            (fun n ↦ probLe_nonneg (channelJointPMF (P n) (W n)) (normMismatchDensity q P n) α)
            (fun n ↦ probLe_le_one (channelJointPMF (P n) (W n)) (normMismatchDensity q P n) α)],
        Set.image_empty, sSup_empty]
    simp_rw [hbot, iSup_const]; exact bot_le
  by_cases hε1 : 1 ≤ ε
  · have hsup1 : ∀ {M : ℕ → ℕ} (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n)),
        Filter.limsup (fun n ↦ stochErrorProb (W n) (q n) (hM n) (C n).encoder) atTop ≤ ε :=
      fun hM C ↦ (Filter.limsup_le_of_le (isBoundedUnder_ge_of_le fun _ ↦
        stochErrorProb_nonneg _ _ _ _).isCoboundedUnder_le
        (Eventually.of_forall fun _ ↦ stochErrorProb_le_one _ _ _ _)).trans hε1
    have mk_ach : ∀ R, 0 ≤ R → IsEpsStochAchievableRate ε W q R := fun R hR ↦ by
      rw [isEpsStochAchievableRate_def]
      exact ⟨hR, fun n ↦ Nat.ceil (Real.exp ((n : ℝ) * R)),
        fun n ↦ (rate_exp_ceil_bounds hR n).1, fun _ ↦ ⟨fun _ _ ↦ Classical.arbitrary X⟩,
        ereal_le_liminf_of_eventually ((eventually_ge_atTop 1).mono fun n hn ↦
          EReal.coe_le_coe_iff.mpr ((rate_exp_ceil_bounds hR n).2 hn).1), hsup1 _ _⟩
    have htop : epsMismatchCapacity ε W q = ⊤ := by
      rw [epsMismatchCapacity_def, sSup_eq_top]; intro b hb
      induction b using EReal.rec with
      | bot => exact ⟨0, ⟨0, mk_ach 0 le_rfl, rfl⟩, EReal.bot_lt_coe 0⟩
      | top => simp at hb
      | coe r => exact ⟨((max 0 (r + 1) : ℝ) : EReal), ⟨_, mk_ach _ (le_max_left _ _), rfl⟩,
          EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (lt_add_one r) (le_max_right _ _))⟩
    rw [htop]; exact le_top
  by_cases hpos : ε < Filter.limsup (minZeroProb W q) atTop
  · simp_rw [(caseA_eq_bot_of_lt_limsup W q hpos).1, iSup_const]; exact bot_le
  · obtain ⟨_, _, h0_ach, _⟩ := caseB_exists_zero_rate_of_limsup_le W q (le_of_not_gt hpos)
    have hcap0 : (0 : EReal) ≤ epsMismatchCapacity ε W q := by
      rw [epsMismatchCapacity_def]; exact le_sSup ⟨0, h0_ach, rfl⟩
    refine ereal_le_of_forall_lt_le fun R hRI ↦ ?_
    by_cases hR : 0 ≤ R
    · obtain ⟨P, hP⟩ := lt_iSup_iff.mp hRI
      rw [epsMismatchCapacity_def]
      exact le_sSup ⟨R, isEpsStochAchievableRate_of_lt_epsSpectralInf_aux W q P hR hP, rfl⟩
    · exact (EReal.coe_le_coe_iff.mpr (le_of_not_ge hR)).trans hcap0

end Helpers

/-! ### General mismatch capacity formula -/

section TheoremCM

variable {X Y : Type*}

/-- Converse direction of Theorem 3: any code sequence with rate strictly above
`⨆ P, spectralInfMismatchRate W q P` has strictly positive asymptotic error `limsup`. -/
theorem mismatchCapacity_converse_of_gt (W : ChannelSeq X Y) (q : MetricSeq X Y)
    {M : ℕ → ℕ} (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n))
    (hgt : (⨆ P : InputDistSeq X, spectralInfMismatchRate W q P) <
      Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop) :
    0 < Filter.limsup (fun n ↦ stochErrorProb (W n) (q n) (hM n) (C n).encoder) atTop := by
  simp_rw [← epsSpectralInfMismatchRate_zero] at hgt
  exact stoch_converse_gt_of_lt_liminf 0 W q hM C hgt

/-- Operational mismatch capacity never exceeds `⨆ P, spectralInfMismatchRate W q P`. -/
theorem mismatchCapacity_le_iSup_spectralInf (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    mismatchCapacity W q ≤ ⨆ P : InputDistSeq X, spectralInfMismatchRate W q P := by
  simpa [epsMismatchCapacity_zero, epsSpectralInfMismatchRate_zero] using
    epsMismatchCapacity_le_iSup_aux 0 W q

/-- Any non-negative rate strictly below `spectralInfMismatchRate W q P` is achievable under
mismatched stochastic likelihood decoding. -/
theorem isStochAchievableRate_of_lt_spectralInf (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) {R : ℝ} (hR : 0 ≤ R)
    (hRI : (R : EReal) < spectralInfMismatchRate W q P) :
    IsStochAchievableRate W q R := by
  rw [← epsSpectralInfMismatchRate_zero] at hRI
  exact (isEpsStochAchievableRate_zero_iff W q R).mp
    (isEpsStochAchievableRate_of_lt_epsSpectralInf_aux W q P hR hRI)

/-- Non-negativity of `⨆ P, spectralInfMismatchRate W q P` is equivalent to the existence of
blockwise codewords whose `q = 0` error probability vanishes asymptotically. -/
theorem nonneg_iSup_spectralInf_iff_exists_zero_error (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    (0 : EReal) ≤ (⨆ P : InputDistSeq X, spectralInfMismatchRate W q P) ↔
      ∃ x₀ : ∀ n, Fin n → X,
        Tendsto (fun n ↦ probLe (channelJointPMF (PMF.pure (x₀ n)) (W n))
          (normMismatchDensity q (fun k ↦ PMF.pure (x₀ k)) n) (-1)) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty X with _ | _
  · constructor
    · intro h; have hempty : IsEmpty (InputDistSeq X) := inputDistSeq_isEmpty_of_isEmpty
      rw [iSup_of_empty] at h; exact absurd h (by simp)
    · rintro ⟨x₀, _⟩; exact isEmptyElim (x₀ 1 ⟨0, Nat.one_pos⟩)
  constructor
  · intro h0
    have hlim0 : Filter.limsup (minZeroProb W q) atTop = 0 := by
      refine le_antisymm ?_ (limsup_nonneg_of_nonneg (minZeroProb_nonneg W q)
        (minZeroProb_le_one W q))
      by_contra hpos
      have hbot := (caseA_eq_bot_of_lt_limsup W q (lt_of_not_ge hpos)).1
      have hsup_bot : (⨆ P : InputDistSeq X, spectralInfMismatchRate W q P) = ⊥ := by
        simp_rw [← epsSpectralInfMismatchRate_zero, hbot, iSup_const]
      rw [hsup_bot] at h0; exact absurd h0 (by simp)
    obtain ⟨x₀, hsup_x₀, _, _⟩ := caseB_exists_zero_rate_of_limsup_le W q hlim0.le
    refine ⟨x₀, ?_⟩
    have htz : Tendsto (fun n ↦ zeroProb W q n (x₀ n)) atTop (𝓝 0) :=
      (limsup_eq_zero_iff_tendsto_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
        (fun n ↦ zeroProb_le_one W q n (x₀ n))).mp
        (le_antisymm hsup_x₀ (limsup_nonneg_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
          (fun n ↦ zeroProb_le_one W q n (x₀ n))))
    have hev : ∀ᶠ n in atTop, probLe (channelJointPMF (PMF.pure (x₀ n)) (W n))
        (normMismatchDensity q (fun k ↦ PMF.pure (x₀ k)) n) (-1) = zeroProb W q n (x₀ n) :=
      (eventually_ge_atTop 1).mono fun n hn ↦ probLe_pure_neg_eq_zeroProb W q hn x₀ (by norm_num)
    exact htz.congr' (hev.mono fun _ h ↦ h.symm)
  · rintro ⟨x₀, ht⟩
    let P₀ : InputDistSeq X := fun k ↦ PMF.pure (x₀ k)
    refine le_trans ?_ (le_iSup (fun P ↦ spectralInfMismatchRate W q P) P₀)
    refine ereal_nonneg_of_forall_neg_le fun α hα ↦ ?_
    rw [spectralInfMismatchRate_def]
    have hev : ∀ᶠ n in atTop, probLe (channelJointPMF (P₀ n) (W n))
        (normMismatchDensity q P₀ n) α = probLe (channelJointPMF (PMF.pure (x₀ n)) (W n))
          (normMismatchDensity q (fun k ↦ PMF.pure (x₀ k)) n) (-1) :=
      (eventually_ge_atTop 1).mono fun n hn ↦ by
        rw [probLe_pure_neg_eq_zeroProb W q hn x₀ hα,
          probLe_pure_neg_eq_zeroProb W q hn x₀ (by norm_num)]
    exact coe_le_pliminf_of_tendsto _ _ (ht.congr' (hev.mono fun _ h ↦ h.symm))

/-- **Theorem 3 (Eq. (38))**: unconditionally for any channel sequence
`W` and metric sequence `q`, the operational mismatch capacity equals
`⨆ P, spectralInfMismatchRate W q P`. -/
theorem mismatchCapacity_eq_iSup_spectralInf (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    mismatchCapacity W q = ⨆ P : InputDistSeq X, spectralInfMismatchRate W q P := by
  simpa [epsMismatchCapacity_zero, epsSpectralInfMismatchRate_zero] using
    epsMismatchCapacity_eq_iSup_aux 0 W q

private lemma exists_rate_err_threshold {X Y : Type*} (W : ChannelSeq X Y) (q : MetricSeq X Y)
    {R : ℝ} (hR : 0 ≤ R) (hRI : (R : EReal) < ⨆ P : InputDistSeq X, spectralInfMismatchRate W q P)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n)) (T : ℕ),
      ∀ n ≥ T, R - δ ≤ codeRate n (M n) ∧
        stochErrorProb (W n) (q n) (hM n) (C n).encoder ≤ δ := by
  obtain ⟨P, hP⟩ := lt_iSup_iff.mp hRI
  have hach := isStochAchievableRate_of_lt_spectralInf W q P hR hP
  rw [isStochAchievableRate_def] at hach
  rcases hach with ⟨_, M, hM, C, hlim, herr⟩
  have hlt : ((R - δ : ℝ) : EReal) < Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (sub_lt_self R hδ)) hlim
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((Filter.eventually_lt_of_lt_liminf hlt).mono fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn).and
      (herr.eventually (Iio_mem_nhds hδ)))
  exact ⟨M, hM, C, T, fun n hn ↦ ⟨(hT n hn).1.le, (hT n hn).2.le⟩⟩

/-- Achievability equivalence in Theorem 3 (Eq. (39)): codes achieving
`⨆ P, spectralInfMismatchRate W q P` with vanishing error exist if and only if
`0 ≤ ⨆ P, spectralInfMismatchRate W q P`. -/
theorem thCM_achievability_iff (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    (0 : EReal) ≤ (⨆ P : InputDistSeq X, spectralInfMismatchRate W q P) ↔
      ∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n)),
        (⨆ P : InputDistSeq X, spectralInfMismatchRate W q P) ≤
          Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ∧
          Tendsto (fun n ↦ stochErrorProb (W n) (q n) (hM n) (C n).encoder) atTop (𝓝 0) := by
  set cap : EReal := ⨆ P : InputDistSeq X, spectralInfMismatchRate W q P
  constructor
  · intro h0
    rcases isEmpty_or_nonempty X with _ | _
    · have hempty : IsEmpty (InputDistSeq X) := inputDistSeq_isEmpty_of_isEmpty; simp [cap] at h0
    by_cases hcap0 : cap = 0
    · rw [hcap0]
      obtain ⟨x₀, hx₀⟩ := (nonneg_iSup_spectralInf_iff_exists_zero_error W q).mp h0
      refine ⟨fun _ ↦ 1, fun _ ↦ Nat.one_pos, fun n ↦ ⟨fun _ ↦ x₀ n⟩, ?_, ?_⟩
      · have hzero : ∀ n, (codeRate n 1 : EReal) = 0 := fun n ↦ by simp [codeRate_def]
        simp_rw [hzero, Filter.liminf_const]; exact le_rfl
      · have hev : ∀ᶠ n in atTop,
            stochErrorProb (W n) (q n) Nat.one_pos (fun _ : Fin 1 ↦ x₀ n) =
              probLe (channelJointPMF (PMF.pure (x₀ n)) (W n))
                (normMismatchDensity q (fun k ↦ PMF.pure (x₀ k)) n) (-1) :=
          (eventually_ge_atTop 1).mono fun n hn ↦ by
            rw [stochErrorProb_single_eq_zeroProb,
              probLe_pure_neg_eq_zeroProb W q hn x₀ (by norm_num)]
        exact hx₀.congr' (hev.mono fun _ h ↦ h.symm)
    · have hcap_pos : 0 < cap := lt_of_le_of_ne h0 (Ne.symm hcap0)
      let R_k : ℕ → ℝ := fun k ↦
        if cap = ⊤ then (k : ℝ) else max 0 (cap.toReal - ((k : ℝ) + 1)⁻¹)
      have hseq : ∀ k : ℕ, ∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n))
          (T : ℕ), ∀ n ≥ T, R_k k - ((k : ℝ) + 1)⁻¹ ≤ codeRate n (M n) ∧
            stochErrorProb (W n) (q n) (hM n) (C n).encoder ≤ ((k : ℝ) + 1)⁻¹ := fun k ↦ by
        have hδ : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        have hR0 : 0 ≤ R_k k := by
          dsimp [R_k]; split_ifs <;> [exact Nat.cast_nonneg k; exact le_max_left _ _]
        have hR_lt : (R_k k : EReal) < ⨆ P, spectralInfMismatchRate W q P := by
          change (R_k k : EReal) < cap; dsimp [R_k]
          by_cases htop : cap = ⊤
          · rw [htop]; exact EReal.coe_lt_top k
          · have hcap_coe : (cap.toReal : EReal) = cap :=
              EReal.coe_toReal htop (lt_of_le_of_lt bot_le hcap_pos).ne'
            have hc_pos : 0 < cap.toReal := by
              rw [← EReal.coe_lt_coe_iff, hcap_coe]; exact hcap_pos
            simp only [htop, ↓reduceIte]; rw [← hcap_coe, EReal.coe_lt_coe_iff]
            exact max_lt hc_pos (sub_lt_self _ hδ)
        exact exists_rate_err_threshold W q hR0 hR_lt _ hδ
      choose M_k hM_k C_k T_k hT_k using hseq
      let N : ℕ → ℕ := Nat.rec (T_k 0) (fun k nk ↦ max (nk + 1) (T_k (k + 1)))
      have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun k ↦
        Nat.lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left _ _)
      have hN_ge_T : ∀ k, T_k k ≤ N k := fun k ↦ by
        cases k with | zero => exact le_rfl | succ _ => exact le_max_right _ _
      let idx : ℕ → ℕ := Nat.rec 0 fun n prev ↦ if N (prev + 1) ≤ n + 1 then prev + 1 else prev
      have hidx : ∀ n, (n < N 0 → idx n = 0) ∧ (N 0 ≤ n → N (idx n) ≤ n) ∧
          n < N (idx n + 1) := fun n ↦ by
        induction n with
        | zero => exact ⟨fun _ ↦ rfl, fun hn ↦ hn,
            lt_of_le_of_lt (Nat.zero_le _) (hN_mono Nat.zero_lt_one)⟩
        | succ n ih =>
          have hstep : idx (n + 1) = if N (idx n + 1) ≤ n + 1 then idx n + 1 else idx n := rfl
          rw [hstep]; split_ifs with h
          · refine ⟨fun hlt ↦ absurd h (not_le_of_gt ?_), fun _ ↦ h,
              Nat.lt_of_le_of_lt ih.2.2 (hN_mono (Nat.lt_succ_self (idx n + 1)))⟩
            simpa [ih.1 (Nat.lt_of_succ_lt hlt)] using hlt.trans (hN_mono Nat.zero_lt_one)
          · refine ⟨fun hlt ↦ ih.1 (Nat.lt_of_succ_lt hlt), fun hn ↦ ?_, not_le.mp h⟩
            rcases lt_or_ge n (N 0) with hlt | hge
            · rw [ih.1 hlt]; exact hn
            · exact (ih.2.1 hge).trans (Nat.le_succ n)
      have hidx_tendsto : Tendsto idx atTop atTop := tendsto_atTop_atTop.mpr fun K ↦
        ⟨N K, fun n hn ↦
          Nat.lt_succ_iff.mp (hN_mono.lt_iff_lt.mp (lt_of_le_of_lt hn (hidx n).2.2))⟩
      refine ⟨fun n ↦ M_k (idx n) n, fun n ↦ hM_k (idx n) n, fun n ↦ C_k (idx n) n, ?_, ?_⟩
      · by_cases htop : cap = ⊤
        · rw [htop, top_le_iff, eq_top_iff]
          refine ereal_le_of_forall_lt_le fun r _ ↦ ereal_le_liminf_of_eventually ?_
          have hev_k : ∀ᶠ n : ℕ in atTop, r + 2 ≤ (Nat.cast (idx n) : ℝ) :=
            (hidx_tendsto.eventually (eventually_ge_atTop (Nat.ceil (r + 2)))).mono
              fun n hn ↦ (Nat.le_ceil (r + 2)).trans (Nat.cast_le.mpr hn)
          refine ((eventually_ge_atTop (N 0)).and hev_k).mono fun n ⟨hn0, hk⟩ ↦ ?_
          rw [EReal.coe_le_coe_iff]
          have h1 := (hT_k (idx n) n ((hN_ge_T (idx n)).trans ((hidx n).2.1 hn0))).1
          have hinv1 : ((Nat.cast (idx n) : ℝ) + 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (idx n)])
          dsimp [R_k] at h1; simp only [htop, ↓reduceIte] at h1; linarith
        · have hcap_coe : (cap.toReal : EReal) = cap :=
            EReal.coe_toReal htop (lt_of_le_of_lt bot_le hcap_pos).ne'
          rw [← hcap_coe]
          refine ereal_le_of_forall_lt_le fun r hr ↦ ?_
          set δ := cap.toReal - r
          have hδ : 0 < δ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr)
          have h2inv : Tendsto (fun k : ℕ ↦ (2 : ℝ) * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_nat_add_one
          have hinv_t : Tendsto (fun n : ℕ ↦ (2 : ℝ) * ((Nat.cast (idx n) : ℝ) + 1)⁻¹)
              atTop (𝓝 0) :=
            h2inv.comp hidx_tendsto
          refine ereal_le_liminf_of_eventually
            (((eventually_ge_atTop (N 0)).and (hinv_t.eventually (Iic_mem_nhds hδ))).mono ?_)
          rintro n ⟨hn0, hinv⟩
          rw [EReal.coe_le_coe_iff]
          have h1 := (hT_k (idx n) n ((hN_ge_T (idx n)).trans ((hidx n).2.1 hn0))).1
          dsimp [R_k, δ] at h1 hinv; simp only [htop, ↓reduceIte] at h1
          linarith [le_max_right 0 (cap.toReal - ((Nat.cast (idx n) : ℝ) + 1)⁻¹)]
      · refine squeeze_zero' (Eventually.of_forall fun n ↦ stochErrorProb_nonneg _ _ _ _)
          ((eventually_ge_atTop (N 0)).mono fun n hn0 ↦
            (hT_k (idx n) n ((hN_ge_T (idx n)).trans ((hidx n).2.1 hn0))).2)
          (tendsto_inv_nat_add_one.comp hidx_tendsto)
  · rintro ⟨M, hM, C, _, herr⟩
    rcases isEmpty_or_nonempty X with _ | _
    · exact False.elim (stochCode_false_of_isEmpty hM C)
    have h0_ach : IsStochAchievableRate W q 0 := by
      rw [isStochAchievableRate_def]
      exact ⟨le_rfl, M, hM, C, ereal_le_liminf_of_eventually (Eventually.of_forall fun n ↦
        EReal.coe_le_coe_iff.mpr (codeRate_nonneg (hM n))), herr⟩
    have h0_cap : (0 : EReal) ≤ mismatchCapacity W q := by
      rw [mismatchCapacity_def]; exact le_sSup ⟨0, h0_ach, rfl⟩
    simpa [cap, ← mismatchCapacity_eq_iSup_spectralInf W q] using h0_cap

/-- Converse statement of Theorem 3: every sequence of codes with rate
strictly exceeding `⨆ P, spectralInfMismatchRate W q P` has `limsup` error probability `> 0`. -/
theorem thCM_converse (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    ∀ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n)),
      (⨆ P : InputDistSeq X, spectralInfMismatchRate W q P) <
        Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop →
      0 < Filter.limsup (fun n ↦ stochErrorProb (W n) (q n) (hM n) (C n).encoder) atTop :=
  fun _ hM C hgt ↦ mismatchCapacity_converse_of_gt W q hM C hgt

end TheoremCM

/-! ### Observations 1–2: Matched capacity and optimal `s = 1` tilting invariance -/

section ObservationsOneTwo

variable {X Y : Type*}

/-- **Section 3 Observation 1**: general operational deterministic channel capacity equals
`⨆ P, spectralInfInfoRate W P`. -/
theorem channelCapacity_eq_iSup_spectralInfInfo (W : ChannelSeq X Y) :
    channelCapacity W = ⨆ P : InputDistSeq X, spectralInfInfoRate W P := by
  rcases isEmpty_or_nonempty X with _ | _
  · have hempty : IsEmpty (InputDistSeq X) := inputDistSeq_isEmpty_of_isEmpty
    rw [iSup_of_empty, channelCapacity_def]
    have hempty_R : {R : ℝ | IsDetAchievableRate W R} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ by
        rw [Set.mem_ofPred_eq, isDetAchievableRate_def] at h
        rcases h with ⟨_, _, hM, C, _, _, _⟩
        exact stochCode_false_of_isEmpty hM C
    rw [hempty_R, Set.image_empty, sSup_empty]
  refine le_antisymm ?_ ?_
  · rw [channelCapacity_def]; refine sSup_le ?_
    rintro _ ⟨R, hach, rfl⟩
    rw [Set.mem_ofPred_eq, isDetAchievableRate_def] at hach
    rcases hach with ⟨_, M, hM, C, dec, hR, herr⟩
    by_contra hlt
    obtain ⟨r, hir, hr_lim⟩ := EReal.exists_between_coe_real ((lt_of_not_ge hlt).trans_le hR)
    obtain ⟨r', hrr', hr'_lim⟩ := EReal.exists_between_coe_real hr_lim
    set γ : ℝ := r' - r
    have hγ : 0 < γ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hrr')
    let P : InputDistSeq X := fun n ↦ codebookPMF (hM n) (C n).encoder
    have hP_lt := lt_of_le_of_lt (le_iSup (fun P' ↦ spectralInfInfoRate W P') P) hir
    rw [spectralInfInfoRate_def] at hP_lt
    obtain ⟨δ, hδ, hfreq⟩ := frequently_probLe_pos_of_pliminf_lt_coe _ _ hP_lt
    have hev_r := (Filter.eventually_lt_of_lt_liminf hr'_lim).mono fun _ h ↦
      EReal.coe_lt_coe_iff.mp h
    have hev_e := (tendsto_exp_neg_mul_rate hγ).eventually (Iio_mem_nhds (half_pos hδ))
    have hfreq_pe : ∃ᶠ n in atTop, δ / 2 ≤ detErrorProb (W n) (hM n) (C n).encoder (dec n) := by
      refine (hfreq.and_eventually ((eventually_ge_atTop 1).and (hev_r.and hev_e))).mono ?_
      rintro n ⟨hprob, hn1, hrate, hexp⟩
      have hconv := det_pe_converse_of_eq hn1 (hM n) (C n) (dec n) W P rfl hγ
      have hmono := probLe_mono (μ := channelJointPMF (P n) (W n)) (f := normMatchedDensity W P n)
        (by dsimp [γ]; linarith : r ≤ codeRate n (M n) - γ)
      linarith
    have hsup_ge := Filter.le_limsup_of_frequently_le hfreq_pe
      (isBoundedUnder_le_of_le fun n ↦ detErrorProb_le_one _ _ _ _)
    rw [herr.limsup_eq] at hsup_ge; linarith
  · have h0_ach : IsDetAchievableRate W 0 := by
      rw [isDetAchievableRate_def]
      let x₀ : X := Classical.arbitrary X
      refine ⟨le_rfl, fun _ ↦ 1, fun _ ↦ Nat.one_pos, fun _ ↦ ⟨fun _ _ ↦ x₀⟩, fun _ _ ↦ 0, ?_, ?_⟩
      · have h0 : ∀ n, (codeRate n 1 : EReal) = 0 := fun n ↦ by simp [codeRate_def]
        simp_rw [h0, Filter.liminf_const]; exact le_rfl
      · have hd : ∀ n, detErrorProb (W n) Nat.one_pos (fun _ : Fin 1 ↦ fun _ ↦ x₀) (fun _ ↦ 0) =
            0 := fun n ↦ by rw [detErrorProb_def]; simp [(W n (fun _ ↦ x₀)).tsum_coe]
        simp_rw [hd]; exact tendsto_const_nhds
    have hcap0 : (0 : EReal) ≤ channelCapacity W := by
      rw [channelCapacity_def]; exact le_sSup ⟨0, h0_ach, rfl⟩
    refine ereal_le_of_forall_lt_le fun R hRI ↦ ?_
    by_cases hR : 0 ≤ R
    · obtain ⟨P, hP⟩ := lt_iSup_iff.mp hRI
      obtain ⟨r, hRr, hrI⟩ := EReal.exists_between_coe_real hP
      rw [spectralInfInfoRate_def] at hrI
      obtain ⟨M, hM, cd, hrate, herr_bd⟩ := exists_code_seq_of_feinstein P W
        (normMatchedDensity W P) (fun n M ↦ StochasticCode X n M × ((Fin n → Y) → Fin M))
        (fun n M hM x ↦ detErrorProb (W n) hM x.1.encoder x.2)
        (fun M hM ↦ (⟨fun _ i ↦ False.elim (Nat.not_lt_zero _ (by omega : i.1 < 0))⟩,
          fun _ ↦ ⟨0, hM⟩))
        (fun _ ↦ 0) tendsto_const_nhds hR (EReal.coe_lt_coe_iff.mp hRr)
        (fun n hn _ hMn _ hγ ↦ by
          obtain ⟨C, dec, hcd⟩ := exists_det_code_feinstein hn hMn (P n) (W n) hγ
          exact ⟨(C, dec), hcd.trans_eq (by
            simp_rw [add_zero]
            congr 1; congr 1; funext z; exact (normMatchedDensity_def W P n z).symm)⟩)
      have hach : IsDetAchievableRate W R := by
        rw [isDetAchievableRate_def]
        refine ⟨hR, M, hM, fun n ↦ (cd n).1, fun n ↦ (cd n).2,
          ereal_le_liminf_of_eventually ((eventually_ge_atTop 1).mono fun n hn ↦
            EReal.coe_le_coe_iff.mpr (hrate n hn)), ?_⟩
        refine squeeze_zero' (Eventually.of_forall fun n ↦ detErrorProb_nonneg _ _ _ _) herr_bd ?_
        simpa using (tendsto_probLe_zero_of_coe_lt_pliminf _ _ hrI).add
          (tendsto_exp_neg_mul_rate (by linarith [EReal.coe_lt_coe_iff.mp hRr]))
      rw [channelCapacity_def]; exact le_sSup ⟨R, hach, rfl⟩
    · exact (EReal.coe_le_coe_iff.mpr (le_of_not_ge hR)).trans hcap0

/-- Mismatch capacity under the matched metric `matchedMetric (W n)` equals `channelCapacity W`.
-/
@[simp] theorem mismatchCapacity_matched (W : ChannelSeq X Y) :
    mismatchCapacity W (fun n ↦ matchedMetric (W n)) = channelCapacity W := by
  rw [mismatchCapacity_eq_iSup_spectralInf, channelCapacity_eq_iSup_spectralInfInfo]
  simp_rw [spectralInfMismatchRate_matched]

/-- Mismatch capacity never exceeds mismatch capacity under the matched metric
(Eq. (51)). -/
theorem mismatchCapacity_le_matched (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    mismatchCapacity W q ≤ mismatchCapacity W (fun n ↦ matchedMetric (W n)) := by
  rw [mismatchCapacity_matched, mismatchCapacity_eq_iSup_spectralInf,
    channelCapacity_eq_iSup_spectralInfInfo]
  exact iSup_mono fun P ↦ spectralInfMismatchRate_le_spectralInfInfoRate W q P

/-- **Section 3 Observation 1 (Eq. (51))**: mismatch capacity never exceeds
operational channel capacity. -/
theorem mismatchCapacity_le_channelCapacity (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    mismatchCapacity W q ≤ channelCapacity W := by
  simpa [mismatchCapacity_matched] using mismatchCapacity_le_matched W q

/-- **Section 3 Observation 2**: for any tilting exponent `s ∈ (0, 1]` and input distribution
sequence `P`, the `s`-tilted spectral inf-rate never exceeds `mismatchCapacity W q`. -/
theorem tiltedSpectralInf_le_mismatchCapacity (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    pliminf (fun n ↦ channelJointPMF (P n) (W n)) (normTiltedMismatchDensity q P s) ≤
      mismatchCapacity W q := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact inputDistSeq_isEmpty_of_isEmpty.elim P
  rcases hs with ⟨hs0, hs1⟩
  set Is := pliminf (fun n ↦ channelJointPMF (P n) (W n)) (normTiltedMismatchDensity q P s)
  have hcap0_lt : ∀ r : ℝ, (r : EReal) < Is → (0 : EReal) ≤ mismatchCapacity W q := fun r hr ↦ by
    have hmin_le : ∀ᶠ n in atTop, minZeroProb W q n ≤
        probLe (channelJointPMF (P n) (W n)) (normTiltedMismatchDensity q P s n) r :=
      (eventually_ge_atTop 1).mono fun n hn1 ↦
        minZeroProb_le_probLe_of_zero_bot W q (P n) (normTiltedMismatchDensity q P s n)
          (fun _ _ hq ↦ by
            rw [normTiltedMismatchDensity_def, tiltedMismatchInfoDensity_def, hq]
            simp only [ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hs0, ENNReal.zero_div,
              ENNReal.log_zero]
            exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hn1)))) r
    have hmin_t := squeeze_zero' (Eventually.of_forall (minZeroProb_nonneg W q)) hmin_le
      (tendsto_probLe_zero_of_coe_lt_pliminf _ _ hr)
    obtain ⟨_, _, h0_ach, _⟩ := caseB_exists_zero_rate_of_limsup_le W q hmin_t.limsup_eq.le
    rw [isEpsStochAchievableRate_zero_iff] at h0_ach
    rw [mismatchCapacity_def]; exact le_sSup ⟨0, h0_ach, rfl⟩
  refine ereal_le_of_forall_lt_le fun R hRI ↦ ?_
  have hcap0 := hcap0_lt R hRI
  by_cases hR : 0 ≤ R
  · obtain ⟨r, hRr, hrI⟩ := EReal.exists_between_coe_real hRI
    obtain ⟨M, hM, C, hrate, herr_bd⟩ := exists_code_seq_of_feinstein P W
      (normTiltedMismatchDensity q P s) (fun n M ↦ StochasticCode X n M)
      (fun n M hM C ↦ stochErrorProb (W n) (q n) hM C.encoder)
      (fun _ _ ↦ ⟨fun _ i ↦ False.elim (Nat.not_lt_zero _ (by omega : i.1 < 0))⟩)
      (fun n ↦ (n : ℝ)⁻¹ * (-Real.log s)) (tendsto_inv_nat_mul_const _)
      hR (EReal.coe_lt_coe_iff.mp hRr)
      (fun n hn _ hMn _ hγ ↦ by
        simpa [sub_eq_add_neg, mul_neg, add_assoc] using
          exists_code_feinstein_s_seq hn hMn P W q hs0 hs1 hγ)
    have hach : IsStochAchievableRate W q R := by
      rw [isStochAchievableRate_def]
      refine ⟨hR, M, hM, C, ereal_le_liminf_of_eventually ((eventually_ge_atTop 1).mono
        fun n hn ↦ EReal.coe_le_coe_iff.mpr (hrate n hn)), ?_⟩
      refine squeeze_zero' (Eventually.of_forall fun n ↦ stochErrorProb_nonneg _ _ _ _) herr_bd ?_
      simpa using (tendsto_probLe_zero_of_coe_lt_pliminf _ _ hrI).add
        (tendsto_exp_neg_mul_rate (by linarith [EReal.coe_lt_coe_iff.mp hRr]))
    rw [mismatchCapacity_def]; exact le_sSup ⟨R, hach, rfl⟩
  · exact (EReal.coe_le_coe_iff.mpr (le_of_not_ge hR)).trans hcap0

/-- **Section 3 Observation 2**: optimizing the `s`-tilted spectral inf-rate over `s ∈ (0, 1]` and
`P` recovers `mismatchCapacity W q` (`s = 1` attains the supremum). -/
theorem iSup_tiltedSpectralInf_eq_mismatchCapacity (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    (⨆ P : InputDistSeq X, ⨆ s ∈ Set.Ioc (0 : ℝ) 1,
        pliminf (fun n ↦ channelJointPMF (P n) (W n)) (normTiltedMismatchDensity q P s)) =
      mismatchCapacity W q := by
  refine le_antisymm
    (iSup_le fun P ↦ iSup_le fun s ↦ iSup_le fun hs ↦
      tiltedSpectralInf_le_mismatchCapacity W q P hs) ?_
  rw [mismatchCapacity_eq_iSup_spectralInf]
  refine iSup_mono fun P ↦ ?_
  calc spectralInfMismatchRate W q P
      = pliminf (fun n ↦ channelJointPMF (P n) (W n)) (normTiltedMismatchDensity q P 1) := by
        rw [spectralInfMismatchRate_def]; congr 1; funext n z
        exact (normTiltedMismatchDensity_one q P n z).symm
    _ ≤ ⨆ s ∈ Set.Ioc (0 : ℝ) 1,
          pliminf (fun n ↦ channelJointPMF (P n) (W n)) (normTiltedMismatchDensity q P s) :=
        le_biSup (f := fun s ↦ pliminf (fun n ↦ channelJointPMF (P n) (W n))
          (normTiltedMismatchDensity q P s)) ⟨zero_lt_one, le_rfl⟩

end ObservationsOneTwo

/-! ### Observation 3: Strong converse equivalence -/

section ObservationThree

/-- **Section 3 Observation 3**: `(W, q)` satisfies the strong converse property if and only if
`⨆ P, spectralInfMismatchRate W q P = ⨆ P, spectralSupMismatchRateHan W q P`. -/
theorem hasStrongConverse_iff {X Y : Type*} (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    HasStrongConverse W q ↔
      (⨆ P : InputDistSeq X, spectralInfMismatchRate W q P) =
        (⨆ P : InputDistSeq X, spectralSupMismatchRateHan W q P) := by
  rcases isEmpty_or_nonempty X with _ | _
  · have hempty : IsEmpty (InputDistSeq X) := inputDistSeq_isEmpty_of_isEmpty
    simp only [iSup_of_empty, iff_true]; rw [hasStrongConverse_def]
    intro _ hM C _; exact False.elim (stochCode_false_of_isEmpty hM C)
  constructor
  · intro hsc
    rw [hasStrongConverse_def] at hsc
    refine le_antisymm (iSup_mono fun P ↦ by
      rw [spectralInfMismatchRate_def, spectralSupMismatchRateHan_def]
      exact pliminf_le_plimsupHan _ _) ?_
    by_contra hlt
    have hstrict := lt_of_not_ge hlt
    by_cases hbot : (⨆ P : InputDistSeq X, spectralInfMismatchRate W q P) = ⊥
    · obtain ⟨r₀, _, hr₀⟩ := EReal.exists_between_coe_real hstrict
      obtain ⟨P, hP⟩ := lt_iSup_iff.mp
        (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (min_le_left r₀ (-1))) hr₀)
      rw [spectralSupMismatchRateHan_def] at hP
      obtain ⟨δ, hδ, hfreq⟩ := frequently_probGe_pos_of_coe_lt_plimsupHan _ _ hP
      let goodProb : ∀ n, (Fin n → X) → ℝ := fun n x ↦
        ((W n x).toOuterMeasure {y | q n x y ≠ 0}).toReal
      have hex : ∀ n, 1 ≤ n →
          δ ≤ probGe (channelJointPMF (P n) (W n)) (normMismatchDensity q P n) (min r₀ (-1)) →
          ∃ x : Fin n → X, δ / 2 ≤ goodProb n x := fun n hn hprob ↦ by
        have hsub : {z | ((min r₀ (-1) : ℝ) : EReal) ≤ normMismatchDensity q P n z} ⊆
            {z | q n z.1 z.2 ≠ 0} := fun ⟨x, y⟩ hz hq0 ↦ by
          rw [Set.mem_ofPred_eq, normMismatchDensity_of_zero q P hn hq0, le_bot_iff] at hz
          exact EReal.coe_ne_bot _ hz
        have hnz : δ ≤ ((channelJointPMF (P n) (W n)).toOuterMeasure
            {z | q n z.1 z.2 ≠ 0}).toReal :=
          hprob.trans (by rw [probGe_def] at hprob ⊢; exact toReal_toOuterMeasure_mono hsub)
        by_contra hnot; push Not at hnot
        have hle_sum : (channelJointPMF (P n) (W n)).toOuterMeasure {z | q n z.1 z.2 ≠ 0} ≤
            ENNReal.ofReal (δ / 2) := by
          rw [channelJointPMF_toOuterMeasure_eq (P n) (W n) (fun x y ↦ q n x y ≠ 0)]
          calc _ ≤ ∑' x : Fin n → X, P n x * ENNReal.ofReal (δ / 2) :=
                tsum_le_tsum fun x ↦ mul_le_mul_of_nonneg_left
                  (by rw [← ENNReal.ofReal_toReal (pmf_outer_ne_top (W n x) _)]
                      exact ENNReal.ofReal_le_ofReal (hnot x).le) zero_le
            _ = ENNReal.ofReal (δ / 2) := by rw [ENNReal.tsum_mul_right, (P n).tsum_coe, one_mul]
        have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_sum
        rw [ENNReal.toReal_ofReal (half_pos hδ).le] at hle_real; linarith
      let x₀ : ∀ n, Fin n → X := fun n ↦
        if h : 1 ≤ n ∧ δ ≤ probGe (channelJointPMF (P n) (W n))
            (normMismatchDensity q P n) (min r₀ (-1))
        then (hex n h.1 h.2).choose else fun _ ↦ Classical.arbitrary X
      let C : ∀ n, StochasticCode X n 1 := fun n ↦ ⟨fun _ ↦ x₀ n⟩
      have hrate_gt : mismatchCapacity W q <
          Filter.liminf (fun n ↦ (codeRate n 1 : EReal)) atTop := by
        rw [mismatchCapacity_eq_iSup_spectralInf, hbot]
        have h0 : ∀ n, (codeRate n 1 : EReal) = 0 := fun n ↦ by simp [codeRate_def]
        simp_rw [h0, Filter.liminf_const]; exact EReal.bot_lt_coe 0
      have ht := hsc (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) C hrate_gt
      have hfreq_err : ∃ᶠ n in atTop,
          stochErrorProb (W n) (q n) Nat.one_pos (C n).encoder ≤ 1 - δ / 2 := by
        refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hprob, hn1⟩ ↦ ?_
        have hx₀ : δ / 2 ≤ goodProb n (x₀ n) := by
          dsimp [x₀]; split_ifs with hcond
          exacts [(hex n hcond.1 hcond.2).choose_spec, absurd ⟨hn1, hprob⟩ hcond]
        have hsum : goodProb n (x₀ n) + zeroProb W q n (x₀ n) = 1 := by
          dsimp [goodProb, zeroProb]
          rw [← ENNReal.toReal_add (pmf_outer_ne_top (W n (x₀ n)) _)
            (pmf_outer_ne_top (W n (x₀ n)) _), PMF.toOuterMeasure_apply,
            PMF.toOuterMeasure_apply, ← tsum_add]
          simp_rw [show ∀ y, {y | q n (x₀ n) y ≠ 0}.indicator (⇑(W n (x₀ n))) y +
            {y | q n (x₀ n) y = 0}.indicator (⇑(W n (x₀ n))) y = W n (x₀ n) y from fun y ↦ by
              by_cases hq : q n (x₀ n) y = 0 <;> simp [hq],
            (W n (x₀ n)).tsum_coe, ENNReal.toReal_one]
        rw [show (C n).encoder = fun _ : Fin 1 ↦ x₀ n from rfl, stochErrorProb_single_eq_zeroProb]
        linarith
      have hev1 := ht.eventually (Ioi_mem_nhds (by linarith : 1 - δ / 4 < 1))
      obtain ⟨n, hle, hgt'⟩ := (hfreq_err.and_eventually hev1).exists
      linarith
    · have hnonneg : (0 : EReal) ≤ ⨆ P : InputDistSeq X, spectralInfMismatchRate W q P := by
        by_contra hlt0
        have hpos : 0 < Filter.limsup (minZeroProb W q) atTop := by
          by_contra hle0
          obtain ⟨_, _, _, h0_sp⟩ := caseB_exists_zero_rate_of_limsup_le W q (le_of_not_gt hle0)
          rw [epsSpectralInfMismatchRate_zero] at h0_sp
          exact hlt0 (h0_sp.trans (le_iSup (fun P ↦ spectralInfMismatchRate W q P) _))
        have hbot' := (caseA_eq_bot_of_lt_limsup W q hpos).1
        exact hbot (by simp_rw [← epsSpectralInfMismatchRate_zero, hbot', iSup_const])
      obtain ⟨R, hIR, hRS⟩ := EReal.exists_between_coe_real hstrict
      obtain ⟨r, hRr, hrS⟩ := EReal.exists_between_coe_real hRS
      have hR_pos : 0 < R := EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hnonneg hIR)
      obtain ⟨P, hP⟩ := lt_iSup_iff.mp hrS
      rw [spectralSupMismatchRateHan_def] at hP
      obtain ⟨δ, hδ, hfreq⟩ := frequently_probGe_pos_of_coe_lt_plimsupHan _ _ hP
      set r' : ℝ := (R + r) / 2
      have hRr_real : R < r := EReal.coe_lt_coe_iff.mp hRr
      obtain ⟨M, hM, C, hrate, herr_bd⟩ := exists_code_seq_of_feinstein P W
        (normMismatchDensity q P) (fun n M ↦ StochasticCode X n M)
        (fun n M hM C ↦ stochErrorProb (W n) (q n) hM C.encoder)
        (fun _ _ ↦ ⟨fun _ i ↦ False.elim (Nat.not_lt_zero _ (by omega : i.1 < 0))⟩)
        (fun _ ↦ 0) tendsto_const_nhds hR_pos.le (r := r') (by dsimp [r']; linarith)
        (fun n hn _ hMn _ hγ ↦ by simpa using exists_code_pe_achiev hn hMn P W q hγ)
      have hrate_gt : mismatchCapacity W q <
          Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop := by
        rw [mismatchCapacity_eq_iSup_spectralInf]
        exact lt_of_lt_of_le hIR (ereal_le_liminf_of_eventually
          ((eventually_ge_atTop 1).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (hrate n hn)))
      have ht := hsc M hM C hrate_gt
      have hexp : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * ((r' - R) / 3)) ≤ δ / 2 :=
        (tendsto_exp_neg_mul_rate (by dsimp [r']; linarith)).eventually
          (Iic_mem_nhds (half_pos hδ))
      have hfreq_err : ∃ᶠ n in atTop,
          stochErrorProb (W n) (q n) (hM n) (C n).encoder ≤ 1 - δ / 2 := by
        refine (hfreq.and_eventually (herr_bd.and hexp)).mono fun n ⟨hprob, hpe, hne⟩ ↦ ?_
        have hle1 := probLe_le_one_sub_probGe_of_lt (channelJointPMF (P n) (W n))
          (normMismatchDensity q P n) (by dsimp [r']; linarith : r' < r)
        linarith
      have hev1 := ht.eventually (Ioi_mem_nhds (by linarith : 1 - δ / 4 < 1))
      obtain ⟨n, hle, hgt'⟩ := (hfreq_err.and_eventually hev1).exists
      linarith
  · intro heq
    rw [hasStrongConverse_def]
    intro M hM C hgt
    rw [mismatchCapacity_eq_iSup_spectralInf, heq] at hgt
    obtain ⟨r, hir, hr_lim⟩ := EReal.exists_between_coe_real hgt
    obtain ⟨r', hrr', hr'_lim⟩ := EReal.exists_between_coe_real hr_lim
    set γ : ℝ := r' - r
    have hγ : 0 < γ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hrr')
    let P : InputDistSeq X := fun n ↦ codebookPMF (hM n) (C n).encoder
    have hP_lt := lt_of_le_of_lt (le_iSup (fun P' ↦ spectralSupMismatchRateHan W q P') P) hir
    rw [spectralSupMismatchRateHan_def] at hP_lt
    have hprob_ge := tendsto_probGe_zero_of_plimsupHan_lt_coe _ _ hP_lt
    have hev_r := (Filter.eventually_lt_of_lt_liminf hr'_lim).mono fun _ h ↦
      EReal.coe_lt_coe_iff.mp h
    have hlo : ∀ᶠ n in atTop,
        1 - probGe (channelJointPMF (P n) (W n)) (normMismatchDensity q P n) r -
          Real.exp (-(n : ℝ) * γ) ≤ stochErrorProb (W n) (q n) (hM n) (C n).encoder := by
      refine ((eventually_ge_atTop 1).and hev_r).mono fun n ⟨hn1, hrate⟩ ↦ ?_
      have hconv := pe_converse_of_eq hn1 (hM n) (C n) W q P rfl hγ
      have hlt_prob := (probLt_le_probLe (channelJointPMF (P n) (W n))
        (normMismatchDensity q P n) r).trans (probLe_mono (μ := channelJointPMF (P n) (W n))
          (f := normMismatchDensity q P n) (by dsimp [γ]; linarith : r ≤ codeRate n (M n) - γ))
      have hsum := probLt_add_probGe (channelJointPMF (P n) (W n)) (normMismatchDensity q P n) r
      linarith
    have ht_lo : Tendsto (fun n ↦ 1 - probGe (channelJointPMF (P n) (W n))
        (normMismatchDensity q P n) r - Real.exp (-(n : ℝ) * γ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hprob_ge).sub (tendsto_exp_neg_mul_rate hγ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo tendsto_const_nhds hlo
      (Eventually.of_forall fun n ↦ stochErrorProb_le_one _ _ _ _)

end ObservationThree

/-! ### Observations 4–5: `ε`-mismatch capacity and generalized `f(q)` decoding -/

section ObservationsFourFive

variable {X Y : Type*}

/-- Converse for `ε`-mismatch capacity:
`epsMismatchCapacity ε W q ≤ ⨆ P, epsSpectralInfMismatchRate ε W q P`. -/
theorem epsMismatchCapacity_le_iSup (ε : ℝ) (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    epsMismatchCapacity ε W q ≤ ⨆ P : InputDistSeq X, epsSpectralInfMismatchRate ε W q P :=
  epsMismatchCapacity_le_iSup_aux ε W q

/-- Any non-negative rate strictly below `epsSpectralInfMismatchRate ε W q P`
is `ε`-achievable. -/
theorem isEpsStochAchievableRate_of_lt_epsSpectralInf {ε : ℝ} (W : ChannelSeq X Y)
    (q : MetricSeq X Y) (P : InputDistSeq X) {R : ℝ} (hR : 0 ≤ R)
    (hRI : (R : EReal) < epsSpectralInfMismatchRate ε W q P) :
    IsEpsStochAchievableRate ε W q R :=
  isEpsStochAchievableRate_of_lt_epsSpectralInf_aux W q P hR hRI

/-- **Section 3 Observation 4**: unconditionally for all `ε : ℝ`, `W`, and `q`,
`epsMismatchCapacity ε W q = ⨆ P, epsSpectralInfMismatchRate ε W q P`. -/
theorem epsMismatchCapacity_eq_iSup (ε : ℝ) (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    epsMismatchCapacity ε W q = ⨆ P : InputDistSeq X, epsSpectralInfMismatchRate ε W q P :=
  epsMismatchCapacity_eq_iSup_aux ε W q

/-- **Section 3 Observation 5**: transformed decoding metric `f(q)` defined pointwise by
`fun n x y ↦ f (q n x y)`. -/
@[nolint defsWithUnderscore]
def compMetric (f : ℝ≥0 → ℝ≥0) (q : MetricSeq X Y) : MetricSeq X Y :=
  fun n x y ↦ f (q n x y)

/-- Definitional unfolding of `compMetric`. -/
theorem compMetric_def (f : ℝ≥0 → ℝ≥0) (q : MetricSeq X Y) :
    compMetric f q = fun n x y ↦ f (q n x y) := by rfl

/-- Pointwise evaluation of `compMetric`. -/
@[simp] theorem compMetric_apply (f : ℝ≥0 → ℝ≥0) (q : MetricSeq X Y) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) : compMetric f q n x y = f (q n x y) := by rfl

/-- Feinstein-type achievability bound for the generalized stochastic decoding metric `f(q)`
(Section 3 Observation 5). -/
theorem exists_code_pe_achiev_comp {n M : ℕ} (hn : 1 ≤ n) (hM : 0 < M)
    (P : InputDistSeq X) (W : ChannelSeq X Y) (f : ℝ≥0 → ℝ≥0) (q : MetricSeq X Y)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : StochasticCode X n M,
      stochErrorProb (W n) (compMetric f q n) hM C.encoder ≤
        probLe (channelJointPMF (P n) (W n)) (normMismatchDensity (compMetric f q) P n)
          (codeRate n M + γ) + Real.exp (-(n : ℝ) * γ) :=
  exists_code_pe_achiev hn hM P W (compMetric f q) hγ

/-- Verdú–Han-type converse lower bound for the generalized stochastic decoding metric `f(q)`
(Section 3 Observation 5). -/
theorem pe_converse_comp {n M : ℕ} (hn : 1 ≤ n) (hM : 0 < M)
    (C : StochasticCode X n M) (W : ChannelSeq X Y) (f : ℝ≥0 → ℝ≥0) (q : MetricSeq X Y)
    {γ : ℝ} (hγ : 0 < γ) :
    probLe (channelJointPMF (codebookPMF hM C.encoder) (W n))
        (fun z ↦ ((n : ℝ)⁻¹ : EReal) *
          mismatchedInfoDensity (codebookPMF hM C.encoder) (compMetric f q n) z.1 z.2)
        (codeRate n M - γ) - Real.exp (-(n : ℝ) * γ) ≤
      stochErrorProb (W n) (compMetric f q n) hM C.encoder :=
  pe_converse hn hM C W (compMetric f q) hγ

/-- Mismatch capacity under the generalized stochastic decoding metric `f(q)`
(Section 3 Observation 5). -/
theorem mismatchCapacity_comp (W : ChannelSeq X Y) (f : ℝ≥0 → ℝ≥0) (q : MetricSeq X Y) :
    mismatchCapacity W (compMetric f q) =
      ⨆ P : InputDistSeq X, spectralInfMismatchRate W (compMetric f q) P :=
  mismatchCapacity_eq_iSup_spectralInf W (compMetric f q)

end ObservationsFourFive

/-! ### Expectation upper bounds under uniform integrability (`Prop:Exp`, `Cor:Exp`) -/

section ExpectationUpperBounds

/-- Uniform integrability together with `L¹` summability yields a uniform bound on
`∑' ω, μ_n(ω) |Z_n(ω)|` and boundedness of `∑' ω, μ_n(ω) Z_n(ω)` above and below. -/
theorem ui_bddAbove_abs_mean {Ω : ℕ → Type*} (μ : ∀ n, PMF (Ω n)) (Z : ∀ n, Ω n → ℝ)
    (hUI : IsPMFSeqUniformIntegrable μ Z)
    (hL1 : ∀ n : ℕ, Summable (fun ω ↦ (μ n ω).toReal * |Z n ω|)) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, (∑' ω : Ω n, (μ n ω).toReal * |Z n ω|) ≤ B) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ∑' ω : Ω n, (μ n ω).toReal * Z n ω) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ∑' ω : Ω n, (μ n ω).toReal * Z n ω) := by
  rw [isPMFSeqUniformIntegrable_def] at hUI
  obtain ⟨K, hK0, hK⟩ := hUI 1 zero_lt_one
  have hbd : ∀ n : ℕ, (∑' ω : Ω n, (μ n ω).toReal * |Z n ω|) ≤ K + 1 := fun n ↦ by
    have hsum1 := (ENNReal.summable_toReal (μ n).tsum_coe_ne_top).mul_right K
    have hsum2 := summable_pmf_mul_ite_of_nonneg (μ n) (fun ω ↦ K ≤ |Z n ω|)
      (fun _ ↦ abs_nonneg _) (hL1 n)
    refine ((hL1 n).tsum_le_tsum (fun ω ↦ ?_) (hsum1.add hsum2)).trans ?_
    · refine (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq (mul_add _ _ _)
      by_cases h : K ≤ |Z n ω|
      · simp [h, hK0.le]
      · simp [h, (lt_of_not_ge h).le]
    · rw [hsum1.tsum_add hsum2, tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]
      linarith [hK n]
  have habs_mean : ∀ n : ℕ, |∑' ω : Ω n, (μ n ω).toReal * Z n ω| ≤ K + 1 := fun n ↦ by
    have hnorm : Summable (fun ω : Ω n ↦ ‖(μ n ω).toReal * Z n ω‖) := by
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using hL1 n
    have hle := norm_tsum_le_tsum_norm hnorm
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] at hle
    exact hle.trans (hbd n)
  exact ⟨⟨K + 1, by linarith, hbd⟩,
    isBoundedUnder_le_of_le fun n ↦ (abs_le.mp (habs_mean n)).2,
    isBoundedUnder_ge_of_le fun n ↦ (abs_le.mp (habs_mean n)).1⟩

private lemma mismatchedInfoDensity_bounds {X Y : Type*} {n : ℕ}
    {P_n : PMF (Fin n → X)} {q_n : StochasticMetric (Fin n → X) (Fin n → Y)}
    {x : Fin n → X} {y : Fin n → Y} (hp0 : P_n x ≠ 0) (hq0 : q_n x y ≠ 0)
    (hden_top : mismatchedDenom P_n q_n y ≠ ⊤) :
    P_n x * (q_n x y : ℝ≥0∞) ≤ mismatchedDenom P_n q_n y ∧
      mismatchedDenom P_n q_n y ≠ 0 ∧
      mismatchedInfoDensity P_n q_n x y ≠ ⊥ ∧
      mismatchedInfoDensity P_n q_n x y ≠ ⊤ := by
  have hle : P_n x * (q_n x y : ℝ≥0∞) ≤ mismatchedDenom P_n q_n y := by
    rw [mismatchedDenom_def]
    exact Summable.le_tsum (f := fun x' ↦ P_n x' * (q_n x' y : ℝ≥0∞))
      CompleteLattice.summable x fun _ _ ↦ zero_le
  have hden0 : mismatchedDenom P_n q_n y ≠ 0 := fun h0 ↦ by
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hle; exact hle.elim hp0 (by exact_mod_cast hq0)
  refine ⟨hle, hden0, ?_, ?_⟩
  · rw [mismatchedInfoDensity_def, ne_eq, ENNReal.log_eq_bot_iff, ENNReal.div_eq_zero_iff]
    exact not_or.mpr ⟨by exact_mod_cast hq0, hden_top⟩
  · rw [mismatchedInfoDensity_def, ne_eq, ENNReal.log_eq_top_iff, ENNReal.div_eq_top]
    rintro (⟨_, h0⟩ | ⟨htop, _⟩); exacts [hden0 h0, ENNReal.coe_ne_top htop]

private lemma normMismatchDensity_eq_coe_real_of_ui {X Y : Type*} (W : ChannelSeq X Y)
    (q : MetricSeq X Y) (P : InputDistSeq X) (hUI : IsNormMismatchUI W q P)
    {n : ℕ} (hn : 1 ≤ n) {z : (Fin n → X) × (Fin n → Y)}
    (hz : channelJointPMF (P n) (W n) z ≠ 0) :
    normMismatchDensity q P n z = (normMismatchDensityReal q P n z : EReal) := by
  rcases z with ⟨x, y⟩
  rw [channelJointPMF_apply] at hz; rw [isNormMismatchUI_def] at hUI
  obtain ⟨hq0, hden_top⟩ := hUI.1 n hn x y hz
  obtain ⟨_, _, hne_bot, hne_top⟩ :=
    mismatchedInfoDensity_bounds (mul_ne_zero_iff.mp hz).1 hq0 hden_top
  rw [normMismatchDensity_def, normMismatchDensityReal_def]
  dsimp only
  rw [EReal.coe_mul, EReal.coe_toReal hne_top hne_bot, EReal.coe_inv]

/-- Rewriting the expected `normMismatchDensityReal` as `(n : ℝ)⁻¹` times the expected
mismatched information density. -/
theorem tsum_normMismatchDensityReal_eq {X Y : Type*} (q : MetricSeq X Y)
    (P : InputDistSeq X) (W : ChannelSeq X Y) (n : ℕ) :
    (∑' z : (Fin n → X) × (Fin n → Y),
        (channelJointPMF (P n) (W n) z).toReal * normMismatchDensityReal q P n z) =
      (n : ℝ)⁻¹ * ∑' z : (Fin n → X) × (Fin n → Y),
        (channelJointPMF (P n) (W n) z).toReal *
          (mismatchedInfoDensity (P n) (q n) z.1 z.2).toReal := by
  rw [← tsum_mul_left]; exact tsum_congr fun z ↦ by rw [normMismatchDensityReal_def]; ring

/-- **Proposition 1**: under `IsNormMismatchUI` and `L¹` summability, the
spectral mismatched inf-information rate is bounded above by the `liminf` of the normalized
expected mismatched information density. -/
theorem propExp {X Y : Type*} (W : ChannelSeq X Y) (q : MetricSeq X Y) (P : InputDistSeq X)
    (hUI : IsNormMismatchUI W q P)
    (hL1 : ∀ n : ℕ, Summable (fun z ↦ (channelJointPMF (P n) (W n) z).toReal *
      |normMismatchDensityReal q P n z|)) :
    spectralInfMismatchRate W q P ≤
      ((Filter.liminf (fun n ↦ ∑' z : (Fin n → X) × (Fin n → Y),
        (channelJointPMF (P n) (W n) z).toReal * normMismatchDensityReal q P n z)
          atTop : ℝ) : EReal) := by
  classical
  let μ : ∀ n, PMF ((Fin n → X) × (Fin n → Y)) := fun n ↦ channelJointPMF (P n) (W n)
  let Z : ∀ n, (Fin n → X) × (Fin n → Y) → ℝ := normMismatchDensityReal q P
  have hUI_copy := hUI; rw [isNormMismatchUI_def] at hUI_copy
  rcases ui_bddAbove_abs_mean μ Z hUI_copy.2 hL1 with ⟨_, hbdd_le, _⟩
  refine ereal_le_of_forall_lt_le fun α hαI ↦ ?_
  rw [EReal.coe_le_coe_iff]; rw [spectralInfMismatchRate_def] at hαI
  have hprob_t := tendsto_probLe_zero_of_coe_lt_pliminf _ _ hαI
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hUI2 := hUI_copy.2; rw [isPMFSeqUniformIntegrable_def] at hUI2
  obtain ⟨K, hK0, hK⟩ := hUI2 ε hε
  have hlower : ∀ n ≥ 1,
      α * (1 - probLe (μ n) (normMismatchDensity q P n) α) -
        (K * probLe (μ n) (normMismatchDensity q P n) α + ε) ≤
      ∑' z, (μ n z).toReal * Z n z := fun n hn ↦ by
    have hsumZ : Summable (fun z ↦ (μ n z).toReal * Z n z) := Summable.of_norm (by
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using hL1 n)
    have hsum_gt : Summable (fun z ↦ (μ n z).toReal * (if α < Z n z then α else 0)) :=
      Summable.of_norm_bounded ((ENNReal.summable_toReal (μ n).tsum_coe_ne_top).mul_right |α|)
        fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (by split_ifs <;> simp) ENNReal.toReal_nonneg
    have hsum_le := summable_pmf_mul_ite_of_nonneg (μ n) (fun z ↦ Z n z ≤ α)
      (fun _ ↦ abs_nonneg _) (hL1 n)
    have hpt1 : ∀ z, (μ n z).toReal * (if α < Z n z then α else 0) -
        (μ n z).toReal * (if Z n z ≤ α then |Z n z| else 0) ≤ (μ n z).toReal * Z n z := fun z ↦ by
      refine le_trans (by rw [← mul_sub]) (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
      by_cases hz : α < Z n z
      · simp [hz, not_le.mpr hz, hz.le]
      · simp [hz, le_of_not_gt hz, neg_abs_le (Z n z)]
    have htsum1 : (∑' z, (μ n z).toReal * (if α < Z n z then α else 0)) -
        (∑' z, (μ n z).toReal * (if Z n z ≤ α then |Z n z| else 0)) ≤
        ∑' z, (μ n z).toReal * Z n z := by
      rw [← hsum_gt.tsum_sub hsum_le]; exact (hsum_gt.sub hsum_le).tsum_le_tsum hpt1 hsumZ
    have heq_gt : (∑' z, (μ n z).toReal * (if α < Z n z then α else 0)) =
        α * (1 - probLe (μ n) (normMismatchDensity q P n) α) := by
      rw [← probGt_eq_one_sub_probLe, probGt_def,
        ← tsum_pmf_toReal_mul_ite (μ n) (fun z ↦ (α : EReal) < normMismatchDensity q P n z) α]
      exact tsum_congr fun z ↦ by
        by_cases hμz : μ n z = 0
        · simp [hμz]
        · simp [normMismatchDensity_eq_coe_real_of_ui W q P hUI hn hμz, Z]
    have hpt2 : ∀ z, (μ n z).toReal * (if Z n z ≤ α then |Z n z| else 0) ≤
        (μ n z).toReal * (if Z n z ≤ α then K else 0) +
        (μ n z).toReal * (if K ≤ |Z n z| then |Z n z| else 0) := fun z ↦ by
      rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      split_ifs <;> linarith [hK0.le, abs_nonneg (Z n z)]
    have hsum_k := summable_pmf_mul_ite_of_nonneg (μ n) (fun z ↦ Z n z ≤ α) (fun _ ↦ hK0.le)
      ((ENNReal.summable_toReal (μ n).tsum_coe_ne_top).mul_right K)
    have hsum_ui := summable_pmf_mul_ite_of_nonneg (μ n) (fun z ↦ K ≤ |Z n z|)
      (fun _ ↦ abs_nonneg _) (hL1 n)
    have heq_le : (∑' z, (μ n z).toReal * (if Z n z ≤ α then K else 0)) =
        K * probLe (μ n) (normMismatchDensity q P n) α := by
      rw [probLe_def,
        ← tsum_pmf_toReal_mul_ite (μ n) (fun z ↦ normMismatchDensity q P n z ≤ (α : EReal)) K]
      exact tsum_congr fun z ↦ by
        by_cases hμz : μ n z = 0
        · simp [hμz]
        · simp [normMismatchDensity_eq_coe_real_of_ui W q P hUI hn hμz, Z]
    have hle_tail : ∑' z, (μ n z).toReal * (if Z n z ≤ α then |Z n z| else 0) ≤
        K * probLe (μ n) (normMismatchDensity q P n) α + ε :=
      ((hsum_le.tsum_le_tsum hpt2 (hsum_k.add hsum_ui)).trans_eq
        (hsum_k.tsum_add hsum_ui)).trans (add_le_add heq_le.le (hK n))
    linarith
  have hlim_l : Tendsto (fun n ↦ α * (1 - probLe (μ n) (normMismatchDensity q P n) α) -
      (K * probLe (μ n) (normMismatchDensity q P n) α + ε)) atTop (𝓝 (α - ε)) := by
    simpa [μ] using
      ((tendsto_const_nhds (x := α)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hprob_t)).sub
        (((tendsto_const_nhds (x := K)).mul hprob_t).add (tendsto_const_nhds (x := ε)))
  linarith [liminf_ge_of_eventually_le_tendsto hbdd_le hlim_l
    ((eventually_ge_atTop 1).mono hlower)]

/-- Finite-alphabet version of Proposition 1, discharging `L¹` summability
automatically. -/
theorem propExp_of_finite {X Y : Type*} [Finite X] [Finite Y] (W : ChannelSeq X Y)
    (q : MetricSeq X Y) (P : InputDistSeq X) (hUI : IsNormMismatchUI W q P) :
    spectralInfMismatchRate W q P ≤
      ((Filter.liminf (fun n ↦ ∑' z : (Fin n → X) × (Fin n → Y),
        (channelJointPMF (P n) (W n) z).toReal * normMismatchDensityReal q P n z)
          atTop : ℝ) : EReal) := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  exact propExp W q P hUI fun n ↦ (hasSum_fintype _).summable

private lemma single_pmf_expectation_le_log_card {X Y : Type*} [Fintype X] [Finite Y]
    (W : ChannelSeq X Y) (q : MetricSeq X Y) {n : ℕ} (hn : 1 ≤ n) (P_n : PMF (Fin n → X)) :
    (n : ℝ)⁻¹ * ∑' z : (Fin n → X) × (Fin n → Y), (channelJointPMF P_n (W n) z).toReal *
        (mismatchedInfoDensity P_n (q n) z.1 z.2).toReal ≤
      Real.log (Fintype.card X) := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [tsum_fintype, Fintype.sum_prod_type]
  have hpt : ∀ (x : Fin n → X) (y : Fin n → Y),
      (channelJointPMF P_n (W n) (x, y)).toReal * (mismatchedInfoDensity P_n (q n) x y).toReal ≤
        (W n x y).toReal * Real.negMulLog (P_n x).toReal := fun x y ↦ by
    rw [channelJointPMF_apply, ENNReal.toReal_mul]
    by_cases hp0 : P_n x = 0
    · simp [hp0]
    have hp_pos : 0 < (P_n x).toReal := ENNReal.toReal_pos hp0 (P_n.apply_ne_top x)
    have hnml_nn : 0 ≤ Real.negMulLog (P_n x).toReal := Real.negMulLog_nonneg hp_pos.le
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using P_n.coe_le_one x))
    by_cases hq0 : q n x y = 0
    · simp only [mismatchedInfoDensity_def, hq0, ENNReal.coe_zero, ENNReal.zero_div,
        ENNReal.log_zero, EReal.toReal_bot, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg hnml_nn
    have hden_top : mismatchedDenom P_n (q n) y ≠ ⊤ := by
      rw [mismatchedDenom_def, tsum_fintype]
      exact ENNReal.sum_ne_top.mpr fun _ _ ↦
        ENNReal.mul_ne_top (P_n.apply_ne_top _) ENNReal.coe_ne_top
    obtain ⟨hle_den, hden0, hne_bot, hne_top⟩ := mismatchedInfoDensity_bounds hp0 hq0 hden_top
    have hratio : (q n x y : ℝ≥0∞) / mismatchedDenom P_n (q n) y ≤ (P_n x)⁻¹ := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl hden0) (Or.inl hden_top)]
      calc (q n x y : ℝ≥0∞)
          = (P_n x)⁻¹ * (P_n x * (q n x y : ℝ≥0∞)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 (P_n.apply_ne_top x), one_mul]
        _ ≤ (P_n x)⁻¹ * mismatchedDenom P_n (q n) y := mul_le_mul_of_nonneg_left hle_den zero_le
    have hlog := ENNReal.log_le_log hratio
    have hlog_inv : ENNReal.log (P_n x)⁻¹ = ((-Real.log (P_n x).toReal : ℝ) : EReal) := by
      conv_lhs =>
        rw [← ENNReal.ofReal_toReal (P_n.apply_ne_top x), ← ENNReal.ofReal_inv_of_pos hp_pos,
          ENNReal.log_ofReal_of_pos (inv_pos.mpr hp_pos), Real.log_inv]
    rw [← mismatchedInfoDensity_def, hlog_inv, ← EReal.coe_toReal hne_top hne_bot,
      EReal.coe_le_coe_iff] at hlog
    calc (P_n x).toReal * (W n x y).toReal * (mismatchedInfoDensity P_n (q n) x y).toReal
        ≤ (P_n x).toReal * (W n x y).toReal * (-Real.log (P_n x).toReal) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg hp_pos.le ENNReal.toReal_nonneg)
      _ = (W n x y).toReal * Real.negMulLog (P_n x).toReal := by rw [Real.negMulLog_def]; ring
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)]
  calc ∑ x : Fin n → X, ∑ y : Fin n → Y,
        (channelJointPMF P_n (W n) (x, y)).toReal * (mismatchedInfoDensity P_n (q n) x y).toReal
      ≤ ∑ x : Fin n → X, ∑ y : Fin n → Y, (W n x y).toReal * Real.negMulLog (P_n x).toReal :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt x y
    _ = ∑ x : Fin n → X, (∑ y : Fin n → Y, (W n x y).toReal) * Real.negMulLog (P_n x).toReal :=
        Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
    _ = pmfShannonEntropyReal P_n := by
        rw [pmfShannonEntropyReal_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show (∑ y : Fin n → Y, (W n x y).toReal) = ∑' y, (W n x y).toReal from
          (tsum_fintype _).symm, tsum_pmf_toReal_eq_one, one_mul]
    _ ≤ Real.log (Fintype.card (Fin n → X) : ℝ) := pmfShannonEntropyReal_le_log_card P_n
    _ = (n : ℝ) * Real.log (Fintype.card X) := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

/-- **Repaired Corollary 1**: under uniform integrability and `L¹` summability
for all input distribution sequences, `mismatchCapacity W q` is upper-bounded by the supremum
over `P` of the `liminf` normalized expectations, and by the `EReal` `liminf` of the `n`-letter
supremum over `P_n`. -/
theorem corExp_repaired_liminf {X Y : Type*} (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (hUI : ∀ P : InputDistSeq X, IsNormMismatchUI W q P)
    (hL1 : ∀ (P : InputDistSeq X) (n : ℕ),
      Summable (fun z ↦ (channelJointPMF (P n) (W n) z).toReal *
        |normMismatchDensityReal q P n z|)) :
    mismatchCapacity W q ≤
      ⨆ P : InputDistSeq X, ((Filter.liminf (fun n ↦ ∑' z : (Fin n → X) × (Fin n → Y),
        (channelJointPMF (P n) (W n) z).toReal * normMismatchDensityReal q P n z)
          atTop : ℝ) : EReal) ∧
      mismatchCapacity W q ≤
        Filter.liminf (fun n ↦ ⨆ P_n : PMF (Fin n → X),
          (((n : ℝ)⁻¹ * ∑' z : (Fin n → X) × (Fin n → Y),
            (channelJointPMF P_n (W n) z).toReal *
              (mismatchedInfoDensity P_n (q n) z.1 z.2).toReal : ℝ) : EReal)) atTop := by
  have h1 : mismatchCapacity W q ≤
      ⨆ P : InputDistSeq X, ((Filter.liminf (fun n ↦ ∑' z : (Fin n → X) × (Fin n → Y),
        (channelJointPMF (P n) (W n) z).toReal * normMismatchDensityReal q P n z)
          atTop : ℝ) : EReal) := by
    rw [mismatchCapacity_eq_iSup_spectralInf]
    exact iSup_mono fun P ↦ propExp W q P (hUI P) (hL1 P)
  refine ⟨h1, h1.trans (iSup_le fun P ↦ ?_)⟩
  have hle_ereal : ∀ n : ℕ,
      ((∑' z : (Fin n → X) × (Fin n → Y),
        (channelJointPMF (P n) (W n) z).toReal * normMismatchDensityReal q P n z : ℝ) : EReal) ≤
      ⨆ P_n : PMF (Fin n → X),
        (((n : ℝ)⁻¹ * ∑' z : (Fin n → X) × (Fin n → Y),
          (channelJointPMF P_n (W n) z).toReal *
            (mismatchedInfoDensity P_n (q n) z.1 z.2).toReal : ℝ) : EReal) := fun n ↦ by
    rw [tsum_normMismatchDensityReal_eq]
    exact le_iSup (fun P_n : PMF (Fin n → X) ↦
      (((n : ℝ)⁻¹ * ∑' z : (Fin n → X) × (Fin n → Y),
        (channelJointPMF P_n (W n) z).toReal *
          (mismatchedInfoDensity P_n (q n) z.1 z.2).toReal : ℝ) : EReal)) (P n)
  refine (ereal_le_of_forall_lt_le fun r hr ↦ ?_).trans
    (Filter.liminf_le_liminf (Eventually.of_forall hle_ereal))
  have hUI_P := hUI P; rw [isNormMismatchUI_def] at hUI_P
  obtain ⟨_, _, hbd⟩ := ui_bddAbove_abs_mean (fun n ↦ channelJointPMF (P n) (W n))
    (normMismatchDensityReal q P) hUI_P.2 (hL1 P)
  exact ereal_le_liminf_of_eventually
    ((Filter.eventually_lt_of_lt_liminf (EReal.coe_lt_coe_iff.mp hr) hbd).mono
      fun _ h ↦ EReal.coe_le_coe_iff.mpr h.le)

/-- Finite-alphabet version of Repaired Corollary 1, using `ℝ`-valued
blockwise suprema and `Filter.liminf` without auxiliary summability or boundedness assumptions.
-/
theorem corExp_repaired_liminf_of_finite {X Y : Type*} [Finite X] [Finite Y]
    (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (hUI : ∀ P : InputDistSeq X, IsNormMismatchUI W q P) :
    mismatchCapacity W q ≤
      ⨆ P : InputDistSeq X, ((Filter.liminf (fun n ↦ ∑' z : (Fin n → X) × (Fin n → Y),
        (channelJointPMF (P n) (W n) z).toReal * normMismatchDensityReal q P n z)
          atTop : ℝ) : EReal) ∧
      mismatchCapacity W q ≤
        ((Filter.liminf (fun n ↦ ⨆ P_n : PMF (Fin n → X),
          (n : ℝ)⁻¹ * ∑' z : (Fin n → X) × (Fin n → Y),
            (channelJointPMF P_n (W n) z).toReal *
              (mismatchedInfoDensity P_n (q n) z.1 z.2).toReal) atTop : ℝ) : EReal) := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  have hL1 : ∀ (P : InputDistSeq X) (n : ℕ),
      Summable (fun z ↦ (channelJointPMF (P n) (W n) z).toReal *
        |normMismatchDensityReal q P n z|) := fun _ _ ↦ (hasSum_fintype _).summable
  have h1 := (corExp_repaired_liminf W q hUI hL1).1
  refine ⟨h1, ?_⟩
  rcases isEmpty_or_nonempty X with _ | _
  · have hempty : IsEmpty (InputDistSeq X) := inputDistSeq_isEmpty_of_isEmpty
    rw [mismatchCapacity_eq_iSup_spectralInf, iSup_of_empty]; exact bot_le
  have hsup_le : ∀ n : ℕ, ⨆ P_n : PMF (Fin n → X),
      (n : ℝ)⁻¹ * ∑' z : (Fin n → X) × (Fin n → Y), (channelJointPMF P_n (W n) z).toReal *
        (mismatchedInfoDensity P_n (q n) z.1 z.2).toReal ≤
      max 0 (Real.log (Fintype.card X)) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have _ : Nonempty (PMF (Fin 0 → X)) := ⟨PMF.pure Fin.elim0⟩
      simp [ciSup_const]
    · exact (ciSup_le fun P_n ↦ single_pmf_expectation_le_log_card W q hn P_n).trans
        (le_max_right _ _)
  refine h1.trans (iSup_le fun P ↦ ?_)
  rw [EReal.coe_le_coe_iff]
  have hUI_P := hUI P; rw [isNormMismatchUI_def] at hUI_P
  have hbd_P := ui_bddAbove_abs_mean (fun n ↦ channelJointPMF (P n) (W n))
    (normMismatchDensityReal q P) hUI_P.2 (hL1 P)
  refine Filter.liminf_le_liminf ?_ hbd_P.2.2
    (isBoundedUnder_le_of_le hsup_le).isCoboundedUnder_ge
  refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
  rw [tsum_normMismatchDensityReal_eq]
  exact le_ciSup ⟨Real.log (Fintype.card X), by
    rintro _ ⟨P_n, rfl⟩; exact single_pmf_expectation_le_log_card W q hn P_n⟩ (P n)

end ExpectationUpperBounds

end Papers.arxiv_2604_17964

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

public import Papers.arxiv_2606_04709.Discrepancy

/-!
# Symmetric Discrepancy, Sign Analysis, and Saturation Asymptotics (§4.2)

Formalization of Corollary 4, Corollary 5, and Proposition 3 (`journal_paper.tex:1501–1575`) of
Ismail Belgacem, *A Bias-Corrected Weighted Logistic Model for Gene Regulatory Networks: Functional
Equivalence with the Product-of-Logistics and Comparison with Weighted-Sum Formulations*
(`arXiv:2606.04709`), together with a compiling counterexample and sharp `O(exp(-2 min_j u_j))`
repair for Eq. (32) (`journal_paper.tex:1570–1574`).

## Main declarations

- `discrepancyPhi_const`, `RegulatoryNetwork.prodReg_sub_bcwReg_symmetric`,
  `RegulatoryNetwork.prodReg_sub_bcwReg_sign_symmetric`
- `prodConstSigmoid_sub_bcwConstSigmoid_asymp_atTop`,
  `prodConstSigmoid_sub_bcwConstSigmoid_asymp_atBot`,
  `RegulatoryNetwork.prodReg_sub_bcwReg_symmetric_asymp_atTop`,
  `RegulatoryNetwork.prodReg_sub_bcwReg_symmetric_asymp_atBot`
- `asymptotic_general_pair_sum_counterexample`,
  `RegulatoryNetwork.asymptotic_general_pair_sum_counterexample`,
  `prodSigmoid_sub_bcw_add_sum_exp_bound`, `prodSigmoid_sub_bcw_asymptotic_repaired`,
  `RegulatoryNetwork.prodReg_sub_bcwReg_asymptotic_repaired`

## Source correspondence

From `journal_paper.tex` (`arXiv:2606.04709`):

- Corollary 4, Eq. (30) (`journal_paper.tex:1501–1511`):
  `discrepancyPhi_const`, `RegulatoryNetwork.prodReg_sub_bcwReg_symmetric`.
- Corollary 5 (`journal_paper.tex:1539–1544`):
  `RegulatoryNetwork.prodReg_sub_bcwReg_sign_symmetric`.
- Proposition 3, Eq. (31)–(32) (`journal_paper.tex:1553–1575`):
  `prodConstSigmoid_sub_bcwConstSigmoid_asymp_atTop`,
  `prodConstSigmoid_sub_bcwConstSigmoid_asymp_atBot`,
  `RegulatoryNetwork.prodReg_sub_bcwReg_symmetric_asymp_atTop`,
  `RegulatoryNetwork.prodReg_sub_bcwReg_symmetric_asymp_atBot`,
  `asymptotic_general_pair_sum_counterexample`,
  `RegulatoryNetwork.asymptotic_general_pair_sum_counterexample`,
  `prodSigmoid_sub_bcw_add_sum_exp_bound`, `prodSigmoid_sub_bcw_asymptotic_repaired`,
  `RegulatoryNetwork.prodReg_sub_bcwReg_asymptotic_repaired`.

## Formalization Notes

- In Proposition 3, Eq. (32) (`journal_paper.tex:1567–1574`, `arXiv:2606.04709`), the general
  `u_j → +∞` expansion states remainder `O(exp(-min_{l ≠ l'} (u_l + u_{l'}))`, omitting quadratic
  diagonal terms `e^{-2 u_l}` from `(1 + e^{-u_l})^{-1}`; the sharp general remainder is
  `O(exp(-2 min_j u_j))` (for `m_i ≥ 2`). See `asymptotic_general_pair_sum_counterexample`,
  `RegulatoryNetwork.asymptotic_general_pair_sum_counterexample`, and
  `prodSigmoid_sub_bcw_asymptotic_repaired`.
-/

public section

open Filter Function Set
open scoped BigOperators Topology

namespace Papers.arxiv_2606_04709

section SymmetricAndAsymptotics

private lemma two_pow_sub_one_pos'' {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
  linarith [pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hm]

private lemma sigmoid_eq_exp_div_one_add_exp' (z : ℝ) :
    Real.sigmoid z = Real.exp z / (1 + Real.exp z) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  field_simp [(Real.exp_pos z).ne']
  ring

private lemma tendsto_finset_sum_nhds {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ j ∈ s, Tendsto (f j) l (𝓝 (g j))) :
    Tendsto (fun a ↦ ∑ j ∈ s, f j a) l (𝓝 (∑ j ∈ s, g j)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds (x := (0 : ℝ))
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Symmetric subset-sum identity: when `u_j = c` on `s`,
`discrepancyPhi s (fun _ ↦ c) = ∑ k ∈ Ico 1 s.card, (choose s.card k : ℝ) * (exp (k * c) - 1)`. -/
theorem discrepancyPhi_const {ι : Type*} (s : Finset ι) (c : ℝ) :
    discrepancyPhi s (fun _ ↦ c) =
      ∑ k ∈ Finset.Ico 1 s.card, (Nat.choose s.card k : ℝ) * (Real.exp ((k : ℝ) * c) - 1) := by
  classical
  rw [discrepancyPhi_def]
  have hmaps : (properNonemptySubsets s : Set (Finset ι)).MapsTo Finset.card
      (Finset.Ico 1 s.card) := by
    intro T hT
    obtain ⟨hsub, hne, hneq⟩ := mem_properNonemptySubsets_iff.mp hT
    rw [Finset.mem_coe, Finset.mem_Ico]
    have hlt : T.card < s.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hsub) fun hcard ↦ hneq ?_
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨Finset.card_pos.mpr hne, hlt⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := properNonemptySubsets s)
    (t := Finset.Ico 1 s.card) (g := Finset.card)
    (f := fun T ↦ Real.exp (∑ _j ∈ T, c) - 1) hmaps
  rw [← hfib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hfilt : (properNonemptySubsets s).filter (fun T ↦ T.card = k) = s.powersetCard k := by
    ext T
    simp only [Finset.mem_filter, mem_properNonemptySubsets_iff, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, -, -⟩, rfl⟩; exact ⟨hsub, rfl⟩
    · rintro ⟨hsub, rfl⟩
      refine ⟨⟨hsub, Finset.card_pos.mp (by omega), fun hTs ↦ ?_⟩, rfl⟩
      rw [hTs] at hk; omega
  have hterm : ∀ T ∈ (properNonemptySubsets s).filter (fun T ↦ T.card = k),
      Real.exp (∑ _j ∈ T, c) - 1 = Real.exp ((k : ℝ) * c) - 1 := by
    intro T hT
    rw [Finset.mem_filter] at hT
    rw [Finset.sum_const, hT.2, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hfilt, Finset.card_powersetCard, nsmul_eq_mul]

/-- Closed-form symmetric discrepancy (`cor:symmetric`): when all regulators `j ∈ regulators i`
carry equal scaled input `u_j = u`,
`f_i^{prod} - f_i^{wgt,bc} =`
`- (exp(m_i u) * ∑_{k=1}^{m_i-1} choose(m_i, k)(exp(k u) - 1)) /`
`((1 + exp u)^{m_i} * ((2^{m_i}-1) + exp(m_i u)))`. -/
theorem RegulatoryNetwork.prodReg_sub_bcwReg_symmetric {n : ℕ} (G : RegulatoryNetwork n)
    (hunit : G.IsUnitMagnitude) {i : Fin n} (hm : 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0)
    {x : Fin n → ℝ} (u : ℝ) (hu : ∀ j ∈ G.regulators i, G.scaledInput i j x = u) :
    G.prodReg i x - G.bcwReg i x =
      -(Real.exp ((G.inDegree i : ℝ) * u) *
          ∑ k ∈ Finset.Ico 1 (G.inDegree i),
            (Nat.choose (G.inDegree i) k : ℝ) * (Real.exp ((k : ℝ) * u) - 1)) /
        ((1 + Real.exp u) ^ G.inDegree i *
          (((2 : ℝ) ^ G.inDegree i - 1) + Real.exp ((G.inDegree i : ℝ) * u))) := by
  have hid := G.prodReg_sub_bcwReg_eq hunit hm hlam x
  have hsumU : G.lam * G.weightedSum i x = (G.inDegree i : ℝ) * u := by
    rw [G.lam_mul_weightedSum_eq_sum_scaledInput, Finset.sum_congr rfl hu, Finset.sum_const,
      ← RegulatoryNetwork.inDegree_def, nsmul_eq_mul]
  have hden : (∏ j ∈ G.regulators i, (1 + Real.exp (G.scaledInput i j x))) =
      (1 + Real.exp u) ^ G.inDegree i := by
    rw [Finset.prod_congr rfl fun j hj ↦ by rw [hu j hj], Finset.prod_const,
      ← RegulatoryNetwork.inDegree_def]
  have hnum : (∑ T ∈ properNonemptySubsets (G.regulators i),
        (Real.exp (∑ j ∈ T, G.scaledInput i j x) - 1)) =
      ∑ k ∈ Finset.Ico 1 (G.inDegree i),
        (Nat.choose (G.inDegree i) k : ℝ) * (Real.exp ((k : ℝ) * u) - 1) := by
    have hphi : (∑ T ∈ properNonemptySubsets (G.regulators i),
          (Real.exp (∑ j ∈ T, G.scaledInput i j x) - 1)) =
        discrepancyPhi (G.regulators i) (fun _ ↦ u) := by
      rw [discrepancyPhi_def]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hsub := (mem_properNonemptySubsets_iff.mp hT).1
      rw [Finset.sum_congr rfl fun j hj ↦ hu j (hsub hj)]
    rw [hphi, discrepancyPhi_const, RegulatoryNetwork.inDegree_def]
  rw [hid]
  dsimp only
  rw [hsumU, hden, hnum]

/-- Pointwise sign of the symmetric discrepancy (`cor:sign`): when `m_i ≥ 2`, `λ ≠ 0`,
`IsUnitMagnitude`, and `u_j = u` on `regulators i`, `f_i^{prod} - f_i^{wgt,bc}` has the opposite
sign to `u`. -/
theorem RegulatoryNetwork.prodReg_sub_bcwReg_sign_symmetric {n : ℕ} (G : RegulatoryNetwork n)
    (hunit : G.IsUnitMagnitude) {i : Fin n} (hm : 2 ≤ G.inDegree i) (hlam : G.lam ≠ 0)
    {x : Fin n → ℝ} (u : ℝ) (hu : ∀ j ∈ G.regulators i, G.scaledInput i j x = u) :
    (0 < u → G.prodReg i x - G.bcwReg i x < 0) ∧
      (u = 0 → G.prodReg i x - G.bcwReg i x = 0) ∧
      (u < 0 → 0 < G.prodReg i x - G.bcwReg i x) := by
  have hsym := G.prodReg_sub_bcwReg_symmetric hunit (by omega) hlam u hu
  have hden : 0 < (1 + Real.exp u) ^ G.inDegree i *
      (((2 : ℝ) ^ G.inDegree i - 1) + Real.exp ((G.inDegree i : ℝ) * u)) := by
    refine mul_pos (pow_pos (by positivity) _) ?_
    linarith [two_pow_sub_one_pos'' (show 1 ≤ G.inDegree i by omega),
      Real.exp_pos ((G.inDegree i : ℝ) * u)]
  have h1mem : 1 ∈ Finset.Ico 1 (G.inDegree i) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hch_pos : (0 : ℝ) < (Nat.choose (G.inDegree i) 1 : ℝ) := by
    rw [Nat.choose_one_right]; exact_mod_cast (by omega : 0 < G.inDegree i)
  rw [hsym]
  refine ⟨fun hupos ↦ ?_, fun hu0 ↦ ?_, fun huneg ↦ ?_⟩
  · have hsum_pos : 0 < ∑ k ∈ Finset.Ico 1 (G.inDegree i),
        (Nat.choose (G.inDegree i) k : ℝ) * (Real.exp ((k : ℝ) * u) - 1) := by
      refine Finset.sum_pos' (fun k hk ↦ ?_) ⟨1, h1mem, ?_⟩
      · have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hku : 0 < (k : ℝ) * u := mul_pos (by exact_mod_cast (by omega : 0 < k)) hupos
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.one_lt_exp_iff.mpr hku])
      · have h1u : 0 < ((1 : ℕ) : ℝ) * u := by simpa using hupos
        exact mul_pos hch_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr h1u))
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (Real.exp_pos _) hsum_pos)) hden
  · simp [hu0]
  · have hsum_neg : ∑ k ∈ Finset.Ico 1 (G.inDegree i),
        (Nat.choose (G.inDegree i) k : ℝ) * (Real.exp ((k : ℝ) * u) - 1) < 0 := by
      rw [← neg_pos, ← Finset.sum_neg_distrib]
      refine Finset.sum_pos' (fun k hk ↦ ?_) ⟨1, h1mem, ?_⟩
      · have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hku : (k : ℝ) * u < 0 :=
          mul_neg_of_pos_of_neg (by exact_mod_cast (by omega : 0 < k)) huneg
        have hexp : Real.exp ((k : ℝ) * u) < 1 := Real.exp_lt_one_iff.mpr hku
        have hnonpos : (Nat.choose (G.inDegree i) k : ℝ) * (Real.exp ((k : ℝ) * u) - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
        linarith
      · have h1u : ((1 : ℕ) : ℝ) * u < 0 := by simpa using huneg
        have hterm_neg : (Nat.choose (G.inDegree i) 1 : ℝ) *
            (Real.exp (((1 : ℕ) : ℝ) * u) - 1) < 0 :=
          mul_neg_of_pos_of_neg hch_pos (sub_neg.mpr (Real.exp_lt_one_iff.mpr h1u))
        linarith
    exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) hsum_neg)) hden

private lemma tendsto_one_add_exp_neg_pow (m : ℕ) :
    Tendsto (fun u : ℝ ↦ (1 + Real.exp (-u)) ^ m) atTop (𝓝 1) := by
  simpa using
    ((tendsto_const_nhds (x := (1 : ℝ))).add
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).pow m

private lemma sum_choose_Ico_eq (m : ℕ) (hm : 2 ≤ m) :
    (∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ)) = (2 : ℝ) ^ m - 2 := by
  have htot : ∑ k ∈ Finset.range (m + 1), Nat.choose m k = 2 ^ m := Nat.sum_range_choose m
  rw [Finset.sum_range_succ, Nat.choose_self, ← Nat.Ico_zero_eq_range,
    ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega : 1 ≤ m),
    Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right] at htot
  have hcast : ((∑ k ∈ Finset.Ico 1 m, Nat.choose m k : ℕ) : ℝ) + 2 = (2 : ℝ) ^ m := by
    exact_mod_cast (by omega : ∑ k ∈ Finset.Ico 1 m, Nat.choose m k + 2 = 2 ^ m)
  push_cast at hcast
  linarith

/-- Leading-order symmetric positive-saturation asymptotics (`prop:asymptotic_rates`): for `m ≥ 2`,
`(σ(u)^m - σ(m u - log(2^m - 1))) / (-m e^{-u}) → 1` as `u → +∞`. -/
theorem prodConstSigmoid_sub_bcwConstSigmoid_asymp_atTop {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun u : ℝ ↦
      (Real.sigmoid u ^ m - Real.sigmoid ((m : ℝ) * u - Real.log ((2 : ℝ) ^ m - 1))) /
        (-(m : ℝ) * Real.exp (-u))) atTop (𝓝 1) := by
  have hid : ∀ u : ℝ,
      (Real.sigmoid u ^ m - Real.sigmoid ((m : ℝ) * u - Real.log ((2 : ℝ) ^ m - 1))) /
          (-(m : ℝ) * Real.exp (-u)) =
        ((∑ k ∈ Finset.Ico 1 m,
            (Nat.choose m k : ℝ) * Real.exp (-((m - 1 - k : ℕ) : ℝ) * u) -
          (∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * u)) /
            (m : ℝ)) /
          ((1 + Real.exp (-u)) ^ m * (((2 : ℝ) ^ m - 1) * Real.exp (-((m : ℝ) * u)) + 1)) := by
    intro u
    have hs := prodSigmoid_sub_bcw_eq (s := (Finset.univ : Finset (Fin m)))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun _ ↦ u)
    dsimp only at hs
    rw [Finset.card_fin, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, prodSigmoid_def,
      Finset.prod_const, Finset.card_fin, Finset.prod_const, Finset.card_fin] at hs
    have hphi : (∑ T ∈ properNonemptySubsets (Finset.univ : Finset (Fin m)),
        (Real.exp (∑ _j ∈ T, u) - 1)) =
      ∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ) * (Real.exp ((k : ℝ) * u) - 1) := by
      simpa only [Finset.card_fin] using
        (discrepancyPhi_def (Finset.univ : Finset (Fin m)) (fun _ ↦ u)).symm.trans
          (discrepancyPhi_const (Finset.univ : Finset (Fin m)) u)
    rw [hphi] at hs
    rw [hs]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hexpm : Real.exp ((m : ℝ) * u) ≠ 0 := Real.exp_ne_zero _
    have hexpn : Real.exp (-u) ≠ 0 := Real.exp_ne_zero _
    have hpow : (1 + Real.exp u) ^ m = Real.exp ((m : ℝ) * u) * (1 + Real.exp (-u)) ^ m := by
      rw [show (1 + Real.exp u) = Real.exp u * (1 + Real.exp (-u)) by
        rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring,
        mul_pow, ← Real.exp_nat_mul]
    have hfac2 : ((2 : ℝ) ^ m - 1) + Real.exp ((m : ℝ) * u) =
        Real.exp ((m : ℝ) * u) * (((2 : ℝ) ^ m - 1) * Real.exp (-((m : ℝ) * u)) + 1) := by
      rw [mul_add, mul_one, mul_left_comm (Real.exp ((m : ℝ) * u)), ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, mul_one, add_comm]
    have hsumsplit :
        (∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ) * (Real.exp ((k : ℝ) * u) - 1)) =
          Real.exp (((m - 1 : ℕ) : ℝ) * u) *
            (∑ k ∈ Finset.Ico 1 m,
              (Nat.choose m k : ℝ) * Real.exp (-((m - 1 - k : ℕ) : ℝ) * u)) -
          ∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k ≤ m - 1 := Nat.le_pred_of_lt (Finset.mem_Ico.mp hk).2
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      have hcast : (k : ℝ) = ((m - 1 : ℕ) : ℝ) - ((m - 1 - k : ℕ) : ℝ) := by
        have h1 : 1 ≤ m := by omega
        zify [h1, hklt]; ring
      rw [hcast]; ring
    have hnum_fact :
        Real.exp ((m : ℝ) * u) *
            (∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ) * (Real.exp ((k : ℝ) * u) - 1)) =
          Real.exp ((m : ℝ) * u) * Real.exp ((m : ℝ) * u) * Real.exp (-u) *
            (∑ k ∈ Finset.Ico 1 m,
              (Nat.choose m k : ℝ) * Real.exp (-((m - 1 - k : ℕ) : ℝ) * u) -
              (∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ)) *
                Real.exp (-((m - 1 : ℕ) : ℝ) * u)) := by
      rw [hsumsplit, mul_sub]
      have hpart1 :
          Real.exp ((m : ℝ) * u) *
              (Real.exp (((m - 1 : ℕ) : ℝ) * u) *
                ∑ k ∈ Finset.Ico 1 m,
                  (Nat.choose m k : ℝ) * Real.exp (-((m - 1 - k : ℕ) : ℝ) * u)) =
            Real.exp ((m : ℝ) * u) * Real.exp ((m : ℝ) * u) * Real.exp (-u) *
              ∑ k ∈ Finset.Ico 1 m,
                (Nat.choose m k : ℝ) * Real.exp (-((m - 1 - k : ℕ) : ℝ) * u) := by
        have harg : Real.exp ((m : ℝ) * u) * Real.exp (((m - 1 : ℕ) : ℝ) * u) =
            Real.exp ((m : ℝ) * u) * Real.exp ((m : ℝ) * u) * Real.exp (-u) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          have h1 : 1 ≤ m := by omega
          have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by zify [h1]
          rw [hm1]; ring
        rw [← mul_assoc, harg]
      have hpart2 :
          Real.exp ((m : ℝ) * u) * (∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ)) =
            Real.exp ((m : ℝ) * u) * Real.exp ((m : ℝ) * u) * Real.exp (-u) *
              ((∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ)) *
                Real.exp (-((m - 1 : ℕ) : ℝ) * u)) := by
        have harg : Real.exp ((m : ℝ) * u) * Real.exp (-u) *
            Real.exp (-((m - 1 : ℕ) : ℝ) * u) = 1 := by
          rw [← Real.exp_add, ← Real.exp_add]
          convert Real.exp_zero using 2
          have h1 : 1 ≤ m := by omega
          have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by zify [h1]
          rw [hm1]; ring
        calc Real.exp ((m : ℝ) * u) * (∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ))
            = Real.exp ((m : ℝ) * u) *
                ((Real.exp ((m : ℝ) * u) * Real.exp (-u) *
                  Real.exp (-((m - 1 : ℕ) : ℝ) * u)) *
                  ∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ)) := by rw [harg, one_mul]
          _ = _ := by ring
      rw [hpart1, hpart2]; ring
    rw [hnum_fact, hpow, hfac2]
    have hd_sub1 : (1 + Real.exp (-u)) ^ m ≠ 0 := by positivity
    have hd_sub2 : ((2 : ℝ) ^ m - 1) * Real.exp (-((m : ℝ) * u)) + 1 ≠ 0 := by
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ m - 1 := two_pow_sub_one_pos'' (by omega)
      positivity
    field_simp [hm_ne, hexpm, hexpn, hd_sub1, hd_sub2]
  have hterm : ∀ k ∈ Finset.Ico 1 m,
      Tendsto (fun u : ℝ ↦ (Nat.choose m k : ℝ) * Real.exp (-((m - 1 - k : ℕ) : ℝ) * u))
        atTop (𝓝 (if k = m - 1 then (m : ℝ) else 0)) := by
    intro k hk
    have hklt : k < m := (Finset.mem_Ico.mp hk).2
    by_cases hkm : k = m - 1
    · subst hkm
      have hchoose : (Nat.choose m (m - 1) : ℝ) = (m : ℝ) := by
        rw [Nat.choose_symm (by omega : 1 ≤ m), Nat.choose_one_right]
      simp [hchoose]
    · have hc : 0 < ((m - 1 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1 - k)
      have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-((m - 1 - k : ℕ) : ℝ) * u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
          |>.congr fun u ↦ by dsimp [Function.comp_def, id]; exact (neg_mul _ u).symm)
      simpa [hkm] using tendsto_const_nhds.mul hexp
  have hsum1 : Tendsto (fun u : ℝ ↦ ∑ k ∈ Finset.Ico 1 m,
      (Nat.choose m k : ℝ) * Real.exp (-((m - 1 - k : ℕ) : ℝ) * u)) atTop
      (𝓝 (∑ k ∈ Finset.Ico 1 m, if k = m - 1 then (m : ℝ) else 0)) :=
    tendsto_finset_sum_nhds _ hterm
  have hm1_mem : m - 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  rw [show (∑ k ∈ Finset.Ico 1 m, if k = m - 1 then (m : ℝ) else 0) = (m : ℝ) by
    rw [Finset.sum_ite_eq']; simp [hm1_mem]] at hsum1
  have hm1pos : 0 < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hexpm1 : Tendsto (fun u : ℝ ↦ Real.exp (-((m - 1 : ℕ) : ℝ) * u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hm1pos))
      |>.congr fun u ↦ by dsimp [Function.comp_def, id]; exact (neg_mul _ u).symm)
  have hnum_all : Tendsto (fun u : ℝ ↦
      ((∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ) * Real.exp (-((m - 1 - k : ℕ) : ℝ) * u) -
        (∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * u)) /
        (m : ℝ))) atTop (𝓝 1) := by
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    simpa [hm_ne] using ((hsum1.sub (tendsto_const_nhds.mul hexpm1)).div_const (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hexpmu : Tendsto (fun u : ℝ ↦ Real.exp (-((m : ℝ) * u))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hm_pos))
  have hden_all : Tendsto (fun u : ℝ ↦
      (1 + Real.exp (-u)) ^ m * (((2 : ℝ) ^ m - 1) * Real.exp (-((m : ℝ) * u)) + 1))
      atTop (𝓝 1) := by
    simpa using (tendsto_one_add_exp_neg_pow m).mul ((tendsto_const_nhds.mul hexpmu).add_const 1)
  exact ((hnum_all.div hden_all one_ne_zero).congr fun u ↦ (hid u).symm).trans (by simp)

/-- Leading-order symmetric negative-saturation asymptotics (`prop:asymptotic_rates`): for `m ≥ 2`,
`(σ(u)^m - σ(m u - log(2^m - 1))) / (((2^m - 2) / (2^m - 1)) * e^{m u}) → 1` as `u → -∞`. -/
theorem prodConstSigmoid_sub_bcwConstSigmoid_asymp_atBot {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun u : ℝ ↦
      (Real.sigmoid u ^ m - Real.sigmoid ((m : ℝ) * u - Real.log ((2 : ℝ) ^ m - 1))) /
        ((((2 : ℝ) ^ m - 2) / ((2 : ℝ) ^ m - 1)) * Real.exp ((m : ℝ) * u))) atBot (𝓝 1) := by
  have h2m1_pos : (0 : ℝ) < (2 : ℝ) ^ m - 1 := two_pow_sub_one_pos'' (by omega)
  have h2m2_pos : (0 : ℝ) < (2 : ℝ) ^ m - 2 := by
    have : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith
  have hid : ∀ u : ℝ,
      (Real.sigmoid u ^ m - Real.sigmoid ((m : ℝ) * u - Real.log ((2 : ℝ) ^ m - 1))) /
          ((((2 : ℝ) ^ m - 2) / ((2 : ℝ) ^ m - 1)) * Real.exp ((m : ℝ) * u)) =
        ((-(∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ) * (Real.exp ((k : ℝ) * u) - 1))) /
          ((2 : ℝ) ^ m - 2)) /
          ((1 + Real.exp u) ^ m *
            (((2 : ℝ) ^ m - 1 + Real.exp ((m : ℝ) * u)) / ((2 : ℝ) ^ m - 1))) := by
    intro u
    have hs := prodSigmoid_sub_bcw_eq (s := (Finset.univ : Finset (Fin m)))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun _ ↦ u)
    dsimp only at hs
    rw [Finset.card_fin, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, prodSigmoid_def,
      Finset.prod_const, Finset.card_fin, Finset.prod_const, Finset.card_fin] at hs
    have hphi : (∑ T ∈ properNonemptySubsets (Finset.univ : Finset (Fin m)),
        (Real.exp (∑ _j ∈ T, u) - 1)) =
      ∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ) * (Real.exp ((k : ℝ) * u) - 1) := by
      simpa only [Finset.card_fin] using
        (discrepancyPhi_def (Finset.univ : Finset (Fin m)) (fun _ ↦ u)).symm.trans
          (discrepancyPhi_const (Finset.univ : Finset (Fin m)) u)
    rw [hphi] at hs
    rw [hs]
    have hexpm : Real.exp ((m : ℝ) * u) ≠ 0 := Real.exp_ne_zero _
    have h1u : (1 + Real.exp u) ^ m ≠ 0 := by positivity
    have h2e : ((2 : ℝ) ^ m - 1) + Real.exp ((m : ℝ) * u) ≠ 0 := by
      linarith [Real.exp_pos ((m : ℝ) * u)]
    field_simp [h2m1_pos.ne', h2m2_pos.ne', hexpm, h1u, h2e]
  have hsum_choose := sum_choose_Ico_eq m hm
  have hterm : ∀ k ∈ Finset.Ico 1 m,
      Tendsto (fun u : ℝ ↦ (Nat.choose m k : ℝ) * (Real.exp ((k : ℝ) * u) - 1))
        atBot (𝓝 (-(Nat.choose m k : ℝ))) := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast (by have := (Finset.mem_Ico.mp hk).1; omega)
    have hexp : Tendsto (fun u : ℝ ↦ Real.exp ((k : ℝ) * u)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hkpos)
    simpa using tendsto_const_nhds.mul (hexp.sub_const 1)
  have hnum : Tendsto (fun u : ℝ ↦
      (-(∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ) * (Real.exp ((k : ℝ) * u) - 1))) /
        ((2 : ℝ) ^ m - 2)) atBot (𝓝 1) := by
    have ht := ((tendsto_finset_sum_nhds _ hterm).neg).div_const ((2 : ℝ) ^ m - 2)
    have hlim : -(∑ k ∈ Finset.Ico 1 m, -(Nat.choose m k : ℝ)) / ((2 : ℝ) ^ m - 2) = 1 := by
      rw [Finset.sum_neg_distrib, neg_neg, hsum_choose, div_self h2m2_pos.ne']
    rwa [hlim] at ht
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hexpmu : Tendsto (fun u : ℝ ↦ Real.exp ((m : ℝ) * u)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hm_pos)
  have hden : Tendsto (fun u : ℝ ↦
      (1 + Real.exp u) ^ m * (((2 : ℝ) ^ m - 1 + Real.exp ((m : ℝ) * u)) / ((2 : ℝ) ^ m - 1)))
      atBot (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ ↦ (1 + Real.exp u) ^ m) atBot (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add Real.tendsto_exp_atBot).pow m
    have h2 : Tendsto (fun u : ℝ ↦
        ((2 : ℝ) ^ m - 1 + Real.exp ((m : ℝ) * u)) / ((2 : ℝ) ^ m - 1)) atBot (𝓝 1) := by
      simpa [div_self h2m1_pos.ne'] using
        ((tendsto_const_nhds (x := (2 : ℝ) ^ m - 1)).add hexpmu).div_const ((2 : ℝ) ^ m - 1)
    simpa using h1.mul h2
  exact ((hnum.div hden one_ne_zero).congr fun u ↦ (hid u).symm).trans (by simp)

/-- Counterexample to literal Eq. (32) in Proposition 3 (`journal_paper.tex:1570–1574`): for
`m = 2` with `u(t) = (t, 3t)` (`u_0, u_1 → +∞`),
`(σ(t) σ(3t) - σ(4t - log 3)) + (e^{-t} + e^{-3t})` equals at least `e^{-2t}/4` for all `t ≥ 0`,
so it is NOT `O(e^{-(u_0 + u_1)}) = O(e^{-4t})` as `t → +∞`. -/
theorem asymptotic_general_pair_sum_counterexample :
    let u : ℝ → Fin 2 → ℝ := fun t j ↦ if j = 0 then t else 3 * t
    (Tendsto (fun t ↦ u t 0) atTop atTop ∧ Tendsto (fun t ↦ u t 1) atTop atTop) ∧
      ¬ ((fun t : ℝ ↦
          prodSigmoid Finset.univ (u t) -
            Real.sigmoid ((∑ j : Fin 2, u t j) - Real.log ((2 : ℝ) ^ 2 - 1)) +
            ∑ j : Fin 2, Real.exp (-u t j))
          =O[atTop] fun t ↦ Real.exp (-((u t 0) + (u t 1)))) := by
  intro u
  refine ⟨⟨tendsto_id, tendsto_id.const_mul_atTop (by norm_num)⟩, fun hO ↦ ?_⟩
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨c, hc⟩ := hO
  rw [eventually_atTop] at hc
  obtain ⟨M, hM⟩ := hc
  let t : ℝ := max (max M 1) (Real.log (4 * |c| + 5))
  have ht0 : 0 ≤ t := le_trans zero_le_one (le_trans (le_max_right M 1) (le_max_left _ _))
  have htM : M ≤ t := le_trans (le_max_left M 1) (le_max_left _ _)
  have htl : Real.log (4 * |c| + 5) ≤ t := le_max_right _ _
  have h1pos : 0 < Real.exp t := Real.exp_pos t
  have h3pos : 0 < Real.exp (3 * t) := Real.exp_pos (3 * t)
  have h1ge : 1 ≤ Real.exp t := Real.one_le_exp ht0
  have h3ge : 1 ≤ Real.exp (3 * t) := Real.one_le_exp (by linarith)
  have hlower : Real.exp (-2 * t) / 4 ≤
      prodSigmoid Finset.univ (u t) -
        Real.sigmoid ((∑ j : Fin 2, u t j) - Real.log ((2 : ℝ) ^ 2 - 1)) +
        ∑ j : Fin 2, Real.exp (-u t j) := by
    have hprod : prodSigmoid Finset.univ (u t) =
        (Real.exp t * Real.exp (3 * t)) / ((1 + Real.exp t) * (1 + Real.exp (3 * t))) := by
      rw [prodSigmoid_def, Fin.prod_univ_two]
      simp only [u, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [sigmoid_eq_exp_div_one_add_exp', sigmoid_eq_exp_div_one_add_exp', div_mul_div_comm]
    have hbcw : Real.sigmoid ((∑ j : Fin 2, u t j) - Real.log ((2 : ℝ) ^ 2 - 1)) ≤ 1 :=
      (Real.sigmoid_lt_one _).le
    have hsum : ∑ j : Fin 2, Real.exp (-u t j) = (Real.exp t)⁻¹ + (Real.exp (3 * t))⁻¹ := by
      rw [Fin.sum_univ_two]
      simp only [u, Fin.isValue, ↓reduceIte, one_ne_zero, Real.exp_neg]
    have hdiff_id :
        (Real.exp t * Real.exp (3 * t)) / ((1 + Real.exp t) * (1 + Real.exp (3 * t))) - 1 +
            ((Real.exp t)⁻¹ + (Real.exp (3 * t))⁻¹) =
          (Real.exp t ^ 2 + Real.exp t * Real.exp (3 * t) + Real.exp (3 * t) ^ 2 +
              Real.exp t + Real.exp (3 * t)) /
            ((1 + Real.exp t) * (1 + Real.exp (3 * t)) * (Real.exp t * Real.exp (3 * t))) := by
      field_simp [h1pos.ne', h3pos.ne']; ring
    have hnum_ge : Real.exp (3 * t) ^ 2 ≤
        Real.exp t ^ 2 + Real.exp t * Real.exp (3 * t) + Real.exp (3 * t) ^ 2 +
          Real.exp t + Real.exp (3 * t) := by
      have hrest : 0 ≤ Real.exp t ^ 2 + Real.exp t * Real.exp (3 * t) +
          Real.exp t + Real.exp (3 * t) := by positivity
      linarith
    have hden_le : (1 + Real.exp t) * (1 + Real.exp (3 * t)) * (Real.exp t * Real.exp (3 * t)) ≤
        4 * Real.exp t ^ 2 * Real.exp (3 * t) ^ 2 := by
      have ha : 1 + Real.exp t ≤ 2 * Real.exp t := by linarith
      have hb : 1 + Real.exp (3 * t) ≤ 2 * Real.exp (3 * t) := by linarith
      have hmul : (1 + Real.exp t) * (1 + Real.exp (3 * t)) ≤
          4 * (Real.exp t * Real.exp (3 * t)) := by nlinarith
      calc (1 + Real.exp t) * (1 + Real.exp (3 * t)) * (Real.exp t * Real.exp (3 * t))
          ≤ 4 * (Real.exp t * Real.exp (3 * t)) * (Real.exp t * Real.exp (3 * t)) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = 4 * Real.exp t ^ 2 * Real.exp (3 * t) ^ 2 := by ring
    have hfrac_ge : Real.exp (-2 * t) / 4 ≤
        (Real.exp t ^ 2 + Real.exp t * Real.exp (3 * t) + Real.exp (3 * t) ^ 2 +
            Real.exp t + Real.exp (3 * t)) /
          ((1 + Real.exp t) * (1 + Real.exp (3 * t)) * (Real.exp t * Real.exp (3 * t))) := by
      have he2 : Real.exp (-2 * t) / 4 =
          Real.exp (3 * t) ^ 2 / (4 * Real.exp t ^ 2 * Real.exp (3 * t) ^ 2) := by
        have hsq : Real.exp (-2 * t) = (Real.exp t ^ 2)⁻¹ := by
          rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, show 2 * t = t + t by ring,
            Real.exp_add, sq]
        rw [hsq]
        field_simp [h1pos.ne', h3pos.ne']
      rw [he2]
      calc Real.exp (3 * t) ^ 2 / (4 * Real.exp t ^ 2 * Real.exp (3 * t) ^ 2)
          ≤ Real.exp (3 * t) ^ 2 /
              ((1 + Real.exp t) * (1 + Real.exp (3 * t)) * (Real.exp t * Real.exp (3 * t))) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
        _ ≤ _ := div_le_div_of_nonneg_right hnum_ge (by positivity)
    rw [hprod, hsum]
    calc Real.exp (-2 * t) / 4
        ≤ (Real.exp t * Real.exp (3 * t)) / ((1 + Real.exp t) * (1 + Real.exp (3 * t))) - 1 +
            ((Real.exp t)⁻¹ + (Real.exp (3 * t))⁻¹) := by rw [hdiff_id]; exact hfrac_ge
      _ ≤ _ := by gcongr
  have hM_t := hM t htM
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hM_t
  have hle_abs : Real.exp (-2 * t) / 4 ≤ |prodSigmoid Finset.univ (u t) -
      Real.sigmoid ((∑ j : Fin 2, u t j) - Real.log ((2 : ℝ) ^ 2 - 1)) +
      ∑ j : Fin 2, Real.exp (-u t j)| :=
    hlower.trans (le_abs_self _)
  have hu_sum : u t 0 + u t 1 = 4 * t := by simp only [u]; norm_num; ring
  have hcomb : Real.exp (-2 * t) / 4 ≤ |c| * Real.exp (-(4 * t)) := by
    have hc1 : c * Real.exp (-((u t 0) + (u t 1))) ≤ |c| * Real.exp (-(4 * t)) := by
      rw [hu_sum]
      exact mul_le_mul_of_nonneg_right (le_abs_self c) (Real.exp_pos _).le
    linarith [hle_abs.trans hM_t]
  have hmul : (4 * Real.exp (4 * t)) * (Real.exp (-2 * t) / 4) ≤
      (4 * Real.exp (4 * t)) * (|c| * Real.exp (-(4 * t))) :=
    mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hlhs : (4 * Real.exp (4 * t)) * (Real.exp (-2 * t) / 4) = Real.exp (2 * t) := by
    calc (4 * Real.exp (4 * t)) * (Real.exp (-2 * t) / 4)
        = Real.exp (4 * t) * Real.exp (-2 * t) := by ring
      _ = Real.exp (4 * t + -2 * t) := (Real.exp_add _ _).symm
      _ = Real.exp (2 * t) := by ring_nf
  have hrhs : (4 * Real.exp (4 * t)) * (|c| * Real.exp (-(4 * t))) = 4 * |c| := by
    calc (4 * Real.exp (4 * t)) * (|c| * Real.exp (-(4 * t)))
        = 4 * |c| * (Real.exp (4 * t) * Real.exp (-(4 * t))) := by ring
      _ = 4 * |c| * Real.exp (4 * t + -(4 * t)) := by rw [Real.exp_add]
      _ = 4 * |c| := by simp
  rw [hlhs, hrhs] at hmul
  have hexp_t : 4 * |c| + 5 ≤ Real.exp t := by
    have hlog := Real.exp_le_exp.mpr htl
    rwa [Real.exp_log (by positivity)] at hlog
  have hexp_2t : Real.exp t ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- `RegulatoryNetwork`-level counterexample to literal Eq. (32) in Proposition 3
(`journal_paper.tex:1570–1574`): there exist a 2-gene network `G` satisfying `HasPosParams` and
`IsUnitMagnitude`, a gene `i` with `inDegree i = 2`, and a trajectory `x : ℝ → Fin 2 → ℝ` with all
scaled inputs `u_j(t) → +∞` as `t → +∞`, such that
`G.prodReg i (x t) - G.bcwReg i (x t) + ∑ j ∈ G.regulators i, exp (-u_j(t))` is NOT
`O(exp (-(u_0(t) + u_1(t))))`. -/
theorem RegulatoryNetwork.asymptotic_general_pair_sum_counterexample :
    ∃ (G : RegulatoryNetwork 2) (i : Fin 2) (x : ℝ → Fin 2 → ℝ),
      G.HasPosParams ∧ G.IsUnitMagnitude ∧ G.inDegree i = 2 ∧
        (∀ j ∈ G.regulators i, Tendsto (fun t ↦ G.scaledInput i j (x t)) atTop atTop) ∧
        ¬ ((fun t : ℝ ↦ G.prodReg i (x t) - G.bcwReg i (x t) +
              ∑ j ∈ G.regulators i, Real.exp (-G.scaledInput i j (x t)))
            =O[atTop] fun t ↦
              Real.exp (-(G.scaledInput i 0 (x t) + G.scaledInput i 1 (x t)))) := by
  let G : RegulatoryNetwork 2 :=
    { κ := fun _ ↦ 1
      γ := fun _ ↦ 1
      lam := 1
      w := fun _ _ ↦ 1
      θ := fun _ _ ↦ 1 }
  let x : ℝ → Fin 2 → ℝ := fun t j ↦ 1 + (if j = 0 then t else 3 * t)
  have hpos : G.HasPosParams :=
    (G.hasPosParams_iff).mpr ⟨one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ _ ↦ one_pos⟩
  have hunit : G.IsUnitMagnitude :=
    (G.isUnitMagnitude_iff).mpr fun _ _ _ ↦ abs_one
  have hreg : G.regulators 0 = Finset.univ := by
    ext j
    simp [G.mem_regulators_iff, G]
  have hdeg : G.inDegree 0 = 2 := by
    rw [G.inDegree_def, hreg, Finset.card_fin]
  have hce := _root_.Papers.arxiv_2606_04709.asymptotic_general_pair_sum_counterexample
  dsimp only at hce
  have htend : ∀ j ∈ G.regulators 0, Tendsto (fun t ↦ G.scaledInput 0 j (x t)) atTop atTop := by
    intro j _
    fin_cases j
    · simpa [G, x] using hce.1.1
    · simpa [G, x] using hce.1.2
  refine ⟨G, 0, x, hpos, hunit, hdeg, htend, fun hO ↦ ?_⟩
  apply hce.2
  refine hO.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ ?_)
  · dsimp only
    rw [G.prodReg_eq_prod_sigmoid_scaledInput hunit 0 (x t),
      G.bcwReg_eq_sigmoid_sub_log (show G.lam ≠ 0 by simp [G]) (x t),
      G.lam_mul_weightedSum_eq_sum_scaledInput 0 (x t), hdeg, hreg, prodSigmoid_def]
    simp [G, x]
  · simp [G, x]

private lemma prod_sub_prod_abs_le' {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ j ∈ s, 0 ≤ f j) (hf1 : ∀ j ∈ s, f j ≤ 1)
    (hg0 : ∀ j ∈ s, 0 ≤ g j) (hg1 : ∀ j ∈ s, g j ≤ 1) :
    |(∏ j ∈ s, f j) - ∏ j ∈ s, g j| ≤ ∑ j ∈ s, |f j - g j| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    simp only [Finset.prod_insert hat, Finset.sum_insert hat]
    have htf0 : 0 ≤ ∏ j ∈ t, f j :=
      Finset.prod_nonneg fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj)
    have htf1 : (∏ j ∈ t, f j) ≤ 1 := Finset.prod_le_one₀
      (fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
      fun j hj ↦ hf1 j (Finset.mem_insert_of_mem hj)
    have hga0 : 0 ≤ g a := hg0 a (Finset.mem_insert_self a t)
    have hga1 : g a ≤ 1 := hg1 a (Finset.mem_insert_self a t)
    have hih := ih (fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hf1 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hg0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hg1 j (Finset.mem_insert_of_mem hj))
    calc |(f a * ∏ j ∈ t, f j) - g a * ∏ j ∈ t, g j|
        = |(f a - g a) * (∏ j ∈ t, f j) + g a * ((∏ j ∈ t, f j) - ∏ j ∈ t, g j)| := by ring_nf
      _ ≤ |(f a - g a) * (∏ j ∈ t, f j)| + |g a * ((∏ j ∈ t, f j) - ∏ j ∈ t, g j)| :=
          abs_add_le _ _
      _ = |f a - g a| * (∏ j ∈ t, f j) + g a * |(∏ j ∈ t, f j) - ∏ j ∈ t, g j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg htf0, abs_of_nonneg hga0]
      _ ≤ |f a - g a| * 1 + 1 * ∑ j ∈ t, |f j - g j| := by gcongr
      _ = |f a - g a| + ∑ j ∈ t, |f j - g j| := by ring

private lemma prod_one_sub_sub_one_sub_sum_le {ι : Type*} (s : Finset ι) {a : ι → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (ha : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ M) :
    |(∏ j ∈ s, (1 - a j)) - (1 - ∑ j ∈ s, a j)| ≤ (s.card : ℝ) ^ 2 * M ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    have hax0 : 0 ≤ a x := (ha x (Finset.mem_insert_self x t)).1
    have haxM : a x ≤ M := (ha x (Finset.mem_insert_self x t)).2
    have hat : ∀ j ∈ t, 0 ≤ a j ∧ a j ≤ M := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hih := ih hat
    have hS0 : 0 ≤ ∑ j ∈ t, a j := Finset.sum_nonneg fun j hj ↦ (hat j hj).1
    have hSM : ∑ j ∈ t, a j ≤ (t.card : ℝ) * M := by
      calc ∑ j ∈ t, a j ≤ ∑ _j ∈ t, M := Finset.sum_le_sum fun j hj ↦ (hat j hj).2
        _ = (t.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    have hid : (1 - a x) * (∏ j ∈ t, (1 - a j)) - (1 - (a x + ∑ j ∈ t, a j)) =
        (1 - a x) * ((∏ j ∈ t, (1 - a j)) - (1 - ∑ j ∈ t, a j)) + a x * ∑ j ∈ t, a j := by
      ring
    rw [Finset.prod_insert hxt, Finset.sum_insert hxt, hid, Finset.card_insert_of_notMem hxt]
    calc |(1 - a x) * ((∏ j ∈ t, (1 - a j)) - (1 - ∑ j ∈ t, a j)) + a x * ∑ j ∈ t, a j|
        ≤ |(1 - a x) * ((∏ j ∈ t, (1 - a j)) - (1 - ∑ j ∈ t, a j))| +
            |a x * ∑ j ∈ t, a j| := abs_add_le _ _
      _ = (1 - a x) * |(∏ j ∈ t, (1 - a j)) - (1 - ∑ j ∈ t, a j)| +
            a x * (∑ j ∈ t, a j) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hax0, abs_of_nonneg hS0]
      _ ≤ 1 * ((t.card : ℝ) ^ 2 * M ^ 2) + M * ((t.card : ℝ) * M) := by
          gcongr; linarith
      _ = ((t.card : ℝ) ^ 2 + (t.card : ℝ)) * M ^ 2 := by ring
      _ ≤ (((t.card + 1 : ℕ) : ℝ)) ^ 2 * M ^ 2 := by
          push_cast; nlinarith [sq_nonneg M, (Nat.cast_nonneg t.card : (0 : ℝ) ≤ t.card)]

/-- Explicit non-asymptotic remainder bound for the general positive-saturation expansion
(`prop:asymptotic_rates` repair): for `|s| ≥ 2` and `0 ≤ m₀ ≤ u_j` for all `j ∈ s`,
`|prodSigmoid s u - σ(U - log(2^{|s|} - 1)) + ∑_{j ∈ s} e^{-u_j}| ≤`
`(|s|^2 + |s| + 2^{|s|} - 1) e^{-2 m₀}`. -/
theorem prodSigmoid_sub_bcw_add_sum_exp_bound {ι : Type*} {s : Finset ι} (hm : 2 ≤ s.card)
    {u : ι → ℝ} (hu : ∀ j ∈ s, 0 ≤ u j) {m₀ : ℝ} (hm0 : 0 ≤ m₀) (hmin : ∀ j ∈ s, m₀ ≤ u j) :
    |prodSigmoid s u -
        Real.sigmoid ((∑ j ∈ s, u j) - Real.log ((2 : ℝ) ^ s.card - 1)) +
        ∑ j ∈ s, Real.exp (-u j)| ≤
      ((s.card : ℝ) ^ 2 + (s.card : ℝ) + ((2 : ℝ) ^ s.card - 1)) * Real.exp (-2 * m₀) := by
  classical
  have hm1 : 1 ≤ s.card := by omega
  have h2m1_pos : (0 : ℝ) < (2 : ℝ) ^ s.card - 1 := two_pow_sub_one_pos'' hm1
  have hM0 : 0 ≤ Real.exp (-m₀) := (Real.exp_pos _).le
  have hM1 : Real.exp (-m₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hMsq : Real.exp (-m₀) ^ 2 = Real.exp (-2 * m₀) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have ha_bounds : ∀ j ∈ s, 0 ≤ Real.exp (-u j) ∧ Real.exp (-u j) ≤ Real.exp (-m₀) :=
    fun j hj ↦ ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (neg_le_neg (hmin j hj))⟩
  have hstep1 : |prodSigmoid s u - ∏ j ∈ s, (1 - Real.exp (-u j))| ≤
      (s.card : ℝ) * Real.exp (-2 * m₀) := by
    rw [prodSigmoid_def]
    have hp := prod_sub_prod_abs_le' s (f := fun j ↦ Real.sigmoid (u j))
      (g := fun j ↦ 1 - Real.exp (-u j))
      (fun _ _ ↦ Real.sigmoid_nonneg _) (fun _ _ ↦ Real.sigmoid_le_one _)
      (fun j hj ↦ by linarith [(ha_bounds j hj).2])
      (fun j hj ↦ by linarith [(ha_bounds j hj).1])
    refine hp.trans ?_
    calc ∑ j ∈ s, |Real.sigmoid (u j) - (1 - Real.exp (-u j))|
        ≤ ∑ _j ∈ s, Real.exp (-2 * m₀) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hid : Real.sigmoid (u j) - (1 - Real.exp (-u j)) =
              Real.exp (-u j) ^ 2 / (1 + Real.exp (-u j)) := by
            rw [Real.sigmoid_def]
            field_simp [(by positivity : 1 + Real.exp (-u j) ≠ 0)]
            ring
          rw [hid, abs_of_nonneg (by positivity)]
          calc Real.exp (-u j) ^ 2 / (1 + Real.exp (-u j))
              ≤ Real.exp (-u j) ^ 2 := div_le_self (sq_nonneg _) (by linarith [Real.exp_pos (-u j)])
            _ ≤ Real.exp (-m₀) ^ 2 := by
                have := (ha_bounds j hj).2
                have := (ha_bounds j hj).1
                nlinarith
            _ = Real.exp (-2 * m₀) := hMsq
      _ = (s.card : ℝ) * Real.exp (-2 * m₀) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hstep2 : |∏ j ∈ s, (1 - Real.exp (-u j)) - (1 - ∑ j ∈ s, Real.exp (-u j))| ≤
      (s.card : ℝ) ^ 2 * Real.exp (-2 * m₀) := by
    simpa [hMsq] using prod_one_sub_sub_one_sub_sum_le s hM0 hM1 ha_bounds
  have hU_ge : 2 * m₀ ≤ ∑ j ∈ s, u j := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    have hsub : ({a, b} : Finset ι) ⊆ s := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> assumption
    calc 2 * m₀ = m₀ + m₀ := by ring
      _ ≤ u a + u b := add_le_add (hmin a ha) (hmin b hb)
      _ = ∑ j ∈ ({a, b} : Finset ι), u j := (Finset.sum_pair hab).symm
      _ ≤ ∑ j ∈ s, u j := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ hu j hj
  have hstep3 : |1 - Real.sigmoid ((∑ j ∈ s, u j) - Real.log ((2 : ℝ) ^ s.card - 1))| ≤
      ((2 : ℝ) ^ s.card - 1) * Real.exp (-2 * m₀) := by
    have hid : 1 - Real.sigmoid ((∑ j ∈ s, u j) - Real.log ((2 : ℝ) ^ s.card - 1)) =
        (((2 : ℝ) ^ s.card - 1) * Real.exp (-(∑ j ∈ s, u j))) /
          (1 + ((2 : ℝ) ^ s.card - 1) * Real.exp (-(∑ j ∈ s, u j))) := by
      rw [Real.sigmoid_def, neg_sub, Real.exp_sub, Real.exp_log h2m1_pos, div_eq_mul_inv,
        ← Real.exp_neg]
      have hd1 : (0 : ℝ) < 1 + ((2 : ℝ) ^ s.card - 1) * Real.exp (-(∑ j ∈ s, u j)) := by positivity
      field_simp [hd1.ne']
      ring
    rw [hid, abs_of_nonneg (by positivity)]
    have hpos1 : (0 : ℝ) ≤ ((2 : ℝ) ^ s.card - 1) * Real.exp (-(∑ j ∈ s, u j)) :=
      mul_nonneg h2m1_pos.le (Real.exp_pos _).le
    calc (((2 : ℝ) ^ s.card - 1) * Real.exp (-(∑ j ∈ s, u j))) /
            (1 + ((2 : ℝ) ^ s.card - 1) * Real.exp (-(∑ j ∈ s, u j)))
        ≤ ((2 : ℝ) ^ s.card - 1) * Real.exp (-(∑ j ∈ s, u j)) :=
          div_le_self hpos1 (by linarith)
      _ ≤ ((2 : ℝ) ^ s.card - 1) * Real.exp (-2 * m₀) := by
          gcongr; linarith
  have hdecomp :
      prodSigmoid s u - Real.sigmoid ((∑ j ∈ s, u j) - Real.log ((2 : ℝ) ^ s.card - 1)) +
          ∑ j ∈ s, Real.exp (-u j) =
        (prodSigmoid s u - ∏ j ∈ s, (1 - Real.exp (-u j))) +
          (∏ j ∈ s, (1 - Real.exp (-u j)) - (1 - ∑ j ∈ s, Real.exp (-u j))) +
          (1 - Real.sigmoid ((∑ j ∈ s, u j) - Real.log ((2 : ℝ) ^ s.card - 1))) := by
    ring
  rw [hdecomp]
  calc |(prodSigmoid s u - ∏ j ∈ s, (1 - Real.exp (-u j))) +
          (∏ j ∈ s, (1 - Real.exp (-u j)) - (1 - ∑ j ∈ s, Real.exp (-u j))) +
          (1 - Real.sigmoid ((∑ j ∈ s, u j) - Real.log ((2 : ℝ) ^ s.card - 1)))|
      ≤ |(prodSigmoid s u - ∏ j ∈ s, (1 - Real.exp (-u j))) +
            (∏ j ∈ s, (1 - Real.exp (-u j)) - (1 - ∑ j ∈ s, Real.exp (-u j)))| +
          |1 - Real.sigmoid ((∑ j ∈ s, u j) - Real.log ((2 : ℝ) ^ s.card - 1))| := abs_add_le _ _
    _ ≤ |prodSigmoid s u - ∏ j ∈ s, (1 - Real.exp (-u j))| +
          |∏ j ∈ s, (1 - Real.exp (-u j)) - (1 - ∑ j ∈ s, Real.exp (-u j))| +
          |1 - Real.sigmoid ((∑ j ∈ s, u j) - Real.log ((2 : ℝ) ^ s.card - 1))| := by
        gcongr; exact abs_add_le _ _
    _ ≤ (s.card : ℝ) * Real.exp (-2 * m₀) + (s.card : ℝ) ^ 2 * Real.exp (-2 * m₀) +
          ((2 : ℝ) ^ s.card - 1) * Real.exp (-2 * m₀) := by gcongr
    _ = ((s.card : ℝ) ^ 2 + (s.card : ℝ) + ((2 : ℝ) ^ s.card - 1)) * Real.exp (-2 * m₀) := by ring

private lemma eventually_finset_forall {α ι : Type*} {l : Filter α} (s : Finset ι)
    {P : ι → α → Prop} (h : ∀ j ∈ s, ∀ᶠ a in l, P j a) :
    ∀ᶠ a in l, ∀ j ∈ s, P j a := by
  classical
  induction s using Finset.induction with
  | empty => exact Eventually.of_forall fun _ _ hj ↦ by simp at hj
  | insert j₀ t hj₀ ih =>
    have h1 := h j₀ (Finset.mem_insert_self j₀ t)
    have h2 := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    filter_upwards [h1, h2] with a ha1 ha2 j hj
    rcases Finset.mem_insert.mp hj with rfl | hjt
    · exact ha1
    · exact ha2 j hjt

/-- Repaired general positive-saturation remainder (`prop:asymptotic_rates`): for `|s| ≥ 2` and
`u_j → +∞` on `s`, `prodSigmoid s u - σ(U - log(2^{|s|} - 1)) + ∑_{j ∈ s} e^{-u_j}` is
`O(exp (-2 min_{j ∈ s} u_j))`. -/
theorem prodSigmoid_sub_bcw_asymptotic_repaired {α ι : Type*} {l : Filter α} {s : Finset ι}
    (hm : 2 ≤ s.card) (u : α → ι → ℝ) (hu : ∀ j ∈ s, Tendsto (fun a ↦ u a j) l atTop) :
    (fun a ↦ prodSigmoid s (u a) -
        Real.sigmoid ((∑ j ∈ s, u a j) - Real.log ((2 : ℝ) ^ s.card - 1)) +
        ∑ j ∈ s, Real.exp (-u a j))
      =O[l] fun a ↦ Real.exp (-2 * s.inf' (Finset.card_pos.mp (by omega)) (u a)) := by
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hev : ∀ᶠ a in l, ∀ j ∈ s, 0 ≤ u a j :=
    eventually_finset_forall s fun j hj ↦ (hu j hj).eventually (eventually_ge_atTop 0)
  rw [Asymptotics.isBigO_iff]
  refine ⟨(s.card : ℝ) ^ 2 + (s.card : ℝ) + ((2 : ℝ) ^ s.card - 1), ?_⟩
  filter_upwards [hev] with a ha
  have hm0 : 0 ≤ s.inf' hsne (u a) := (Finset.le_inf'_iff hsne (u a)).mpr ha
  have hmin : ∀ j ∈ s, s.inf' hsne (u a) ≤ u a j := fun j hj ↦ Finset.inf'_le (u a) hj
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact prodSigmoid_sub_bcw_add_sum_exp_bound hm ha hm0 hmin

/-- Repaired positive-saturation remainder for `RegulatoryNetwork` (`prop:asymptotic_rates`): under
`IsUnitMagnitude`, `m_i ≥ 2`, `λ ≠ 0`, and `u_j = scaledInput i j x → +∞` for all
`j ∈ regulators i`,
`f_i^{prod} - f_i^{wgt,bc} + ∑_{j ∈ regulators i} e^{-u_j} = O(exp (-2 min_{j} u_j))`. -/
theorem RegulatoryNetwork.prodReg_sub_bcwReg_asymptotic_repaired {n : ℕ} {α : Type*}
    {l : Filter α} (G : RegulatoryNetwork n) (hunit : G.IsUnitMagnitude) {i : Fin n}
    (hm : 2 ≤ G.inDegree i) (hlam : G.lam ≠ 0) (x : α → Fin n → ℝ)
    (hu : ∀ j ∈ G.regulators i, Tendsto (fun a ↦ G.scaledInput i j (x a)) l atTop) :
    (fun a ↦ G.prodReg i (x a) - G.bcwReg i (x a) +
        ∑ j ∈ G.regulators i, Real.exp (-G.scaledInput i j (x a)))
      =O[l] fun a ↦
        Real.exp (-2 * (G.regulators i).inf'
          (Finset.card_pos.mp (by rw [← RegulatoryNetwork.inDegree_def]; omega))
          (fun j ↦ G.scaledInput i j (x a))) := by
  have hm' : 2 ≤ (G.regulators i).card := by rwa [← RegulatoryNetwork.inDegree_def]
  have hsig := prodSigmoid_sub_bcw_asymptotic_repaired (s := G.regulators i) hm'
    (fun a j ↦ G.scaledInput i j (x a)) hu
  refine hsig.congr' (Eventually.of_forall fun a ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [prodSigmoid_def, ← G.prodReg_eq_prod_sigmoid_scaledInput hunit i (x a),
    ← G.lam_mul_weightedSum_eq_sum_scaledInput i (x a), ← RegulatoryNetwork.inDegree_def,
    ← G.bcwReg_eq_sigmoid_sub_log hlam (x a)]

/-- Leading-order symmetric positive-saturation asymptotics for `RegulatoryNetwork`
(`prop:asymptotic_rates`, `eq:asymptotic_rates`): when `IsUnitMagnitude`, `m_i ≥ 2`, `λ ≠ 0`, and
all regulators `j ∈ regulators i` carry common input `u a → +∞`,
`(f_i^{prod}(x a) - f_i^{wgt,bc}(x a)) / (-m_i e^{-u a}) → 1`. -/
theorem RegulatoryNetwork.prodReg_sub_bcwReg_symmetric_asymp_atTop {n : ℕ} {α : Type*}
    {l : Filter α} (G : RegulatoryNetwork n) (hunit : G.IsUnitMagnitude) {i : Fin n}
    (hm : 2 ≤ G.inDegree i) (hlam : G.lam ≠ 0) (x : α → Fin n → ℝ) (u : α → ℝ)
    (hu_eq : ∀ a, ∀ j ∈ G.regulators i, G.scaledInput i j (x a) = u a)
    (hu_top : Tendsto u l atTop) :
    Tendsto (fun a ↦
        (G.prodReg i (x a) - G.bcwReg i (x a)) / (-(G.inDegree i : ℝ) * Real.exp (-u a)))
      l (𝓝 1) := by
  have hcomp := (prodConstSigmoid_sub_bcwConstSigmoid_asymp_atTop hm).comp hu_top
  refine hcomp.congr fun a ↦ ?_
  dsimp only [Function.comp_def]
  have hp : G.prodReg i (x a) = Real.sigmoid (u a) ^ G.inDegree i := by
    rw [G.prodReg_eq_prod_sigmoid_scaledInput hunit i (x a),
      Finset.prod_congr rfl fun j hj ↦ by rw [hu_eq a j hj], Finset.prod_const,
      ← RegulatoryNetwork.inDegree_def]
  have hb : G.bcwReg i (x a) =
      Real.sigmoid ((G.inDegree i : ℝ) * u a - Real.log ((2 : ℝ) ^ G.inDegree i - 1)) := by
    rw [G.bcwReg_eq_sigmoid_sub_log hlam (x a), G.lam_mul_weightedSum_eq_sum_scaledInput,
      Finset.sum_congr rfl fun j hj ↦ hu_eq a j hj, Finset.sum_const, nsmul_eq_mul,
      ← RegulatoryNetwork.inDegree_def]
  rw [hp, hb]

/-- Leading-order symmetric negative-saturation asymptotics for `RegulatoryNetwork`
(`prop:asymptotic_rates`, `eq:asymptotic_rates`): when `IsUnitMagnitude`, `m_i ≥ 2`, `λ ≠ 0`, and
all regulators `j ∈ regulators i` carry common input `u a → -∞`,
`(f_i^{prod}(x a) - f_i^{wgt,bc}(x a)) / (((2^{m_i} - 2) / (2^{m_i} - 1)) e^{m_i u a}) → 1`. -/
theorem RegulatoryNetwork.prodReg_sub_bcwReg_symmetric_asymp_atBot {n : ℕ} {α : Type*}
    {l : Filter α} (G : RegulatoryNetwork n) (hunit : G.IsUnitMagnitude) {i : Fin n}
    (hm : 2 ≤ G.inDegree i) (hlam : G.lam ≠ 0) (x : α → Fin n → ℝ) (u : α → ℝ)
    (hu_eq : ∀ a, ∀ j ∈ G.regulators i, G.scaledInput i j (x a) = u a)
    (hu_bot : Tendsto u l atBot) :
    Tendsto (fun a ↦
        (G.prodReg i (x a) - G.bcwReg i (x a)) /
          ((((2 : ℝ) ^ G.inDegree i - 2) / ((2 : ℝ) ^ G.inDegree i - 1)) *
            Real.exp ((G.inDegree i : ℝ) * u a)))
      l (𝓝 1) := by
  have hcomp := (prodConstSigmoid_sub_bcwConstSigmoid_asymp_atBot hm).comp hu_bot
  refine hcomp.congr fun a ↦ ?_
  dsimp only [Function.comp_def]
  have hp : G.prodReg i (x a) = Real.sigmoid (u a) ^ G.inDegree i := by
    rw [G.prodReg_eq_prod_sigmoid_scaledInput hunit i (x a),
      Finset.prod_congr rfl fun j hj ↦ by rw [hu_eq a j hj], Finset.prod_const,
      ← RegulatoryNetwork.inDegree_def]
  have hb : G.bcwReg i (x a) =
      Real.sigmoid ((G.inDegree i : ℝ) * u a - Real.log ((2 : ℝ) ^ G.inDegree i - 1)) := by
    rw [G.bcwReg_eq_sigmoid_sub_log hlam (x a), G.lam_mul_weightedSum_eq_sum_scaledInput,
      Finset.sum_congr rfl fun j hj ↦ hu_eq a j hj, Finset.sum_const, nsmul_eq_mul,
      ← RegulatoryNetwork.inDegree_def]
  rw [hp, hb]

end SymmetricAndAsymptotics

end Papers.arxiv_2606_04709
